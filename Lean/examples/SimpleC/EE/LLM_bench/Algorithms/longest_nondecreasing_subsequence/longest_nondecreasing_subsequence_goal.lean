import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program
import SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program_spec
import SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program
open SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance longest_nondecreasing_subsequence_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def lengthOfLNDS_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) ,
forall (PreH1 : ((0 : Int) <= numsSize)) (PreH2 : (numsSize <= 100000)) (PreH3 : (((@Zlength Int) (l)) = numsSize)) ,
  ((( &( "fill" ) )) # Int |->_)
  ** (intArray.undef_full ( &( "tails" ) ) 100000)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** (intArray.full nums numsSize l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def lengthOfLNDS_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (initialized : (List Int)) (fill : Int) ,
forall (PreH1 : (fill < numsSize)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : ((0 : Int) <= fill)) (PreH6 : (fill <= numsSize)) (PreH7 : (((@Zlength Int) (initialized)) = fill)) ,
  ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "fill" ) )) # Int |-> (fill))
  ** (intArray.full nums numsSize l)
  ** (intArray.seg ( &( "tails" ) ) (0 : Int) fill initialized)
  ** (intArray.undef_seg ( &( "tails" ) ) fill 100000)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def lengthOfLNDS_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (initialized : (List Int)) (fill : Int) ,
forall (PreH1 : (fill < numsSize)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : ((0 : Int) <= fill)) (PreH6 : (fill <= numsSize)) (PreH7 : (((@Zlength Int) (initialized)) = fill)) ,
  (intArray.seg ( &( "tails" ) ) (0 : Int) (fill + 1) (initialized ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "tails" ) ) (fill + 1) 100000)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "fill" ) )) # Int |-> (fill))
  ** (intArray.full nums numsSize l)
|--
  “ ((fill + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (fill + 1)) ”

noncomputable def lengthOfLNDS_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (initialized : (List Int)) (fill : Int) ,
forall (PreH1 : (fill < numsSize)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : ((0 : Int) <= fill)) (PreH6 : (fill <= numsSize)) (PreH7 : (((@Zlength Int) (initialized)) = fill)) ,
  (intArray.seg ( &( "tails" ) ) (0 : Int) (fill + 1) (initialized ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "tails" ) ) (fill + 1) 100000)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "fill" ) )) # Int |-> (fill))
  ** (intArray.full nums numsSize l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def lengthOfLNDS_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (initialized : (List Int)) (fill : Int) ,
forall (PreH1 : (fill >= numsSize)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : ((0 : Int) <= fill)) (PreH6 : (fill <= numsSize)) (PreH7 : (((@Zlength Int) (initialized)) = fill)) ,
  ((( &( "len" ) )) # Int |->_)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** (intArray.full nums numsSize l)
  ** (intArray.seg ( &( "tails" ) ) (0 : Int) fill initialized)
  ** (intArray.undef_seg ( &( "tails" ) ) fill 100000)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def lengthOfLNDS_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (initialized : (List Int)) (fill : Int) ,
forall (PreH1 : (fill >= numsSize)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : ((0 : Int) <= fill)) (PreH6 : (fill <= numsSize)) (PreH7 : (((@Zlength Int) (initialized)) = fill)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "len" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** (intArray.full nums numsSize l)
  ** (intArray.seg ( &( "tails" ) ) (0 : Int) fill initialized)
  ** (intArray.undef_seg ( &( "tails" ) ) fill 100000)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def lengthOfLNDS_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (tails_cur : (List Int)) (i : Int) (len : Int) ,
forall (PreH1 : (i < numsSize)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (((@Zlength Int) (tails_cur)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= numsSize)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= i)) (PreH10 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH11 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH12 : (LNDSOptimalLength l i len)) (PreH13 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) ,
  ((( &( "left" ) )) # Int |->_)
  ** (intArray.full nums numsSize l)
  ** ((( &( "x" ) )) # Int |-> ((Znth i l (0 : Int))))
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (intArray.full ( &( "tails" ) ) numsSize tails_cur)
  ** (intArray.undef_seg ( &( "tails" ) ) numsSize 100000)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def lengthOfLNDS_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (nums : Int) (numsSize : Int) (tails_cur : (List Int)) (i : Int) (len : Int) (x : Int) (left : Int) (right : Int) ,
forall (PreH1 : (left < right)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (((@Zlength Int) (tails_cur)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l (0 : Int)))) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left <= right)) (PreH13 : (right <= len)) (PreH14 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH15 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH16 : (LNDSOptimalLength l i len)) (PreH17 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH18 : (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len x left right)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** (intArray.full nums numsSize l)
  ** (intArray.full ( &( "tails" ) ) numsSize tails_cur)
  ** (intArray.undef_seg ( &( "tails" ) ) numsSize 100000)
|--
  “ ((left + (Z.quot (right - left) 2)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (left + (Z.quot (right - left) 2))) ”
) ∨
(
forall (l : (List Int)) (nums : Int) (numsSize : Int) (tails_cur : (List Int)) (i : Int) (len : Int) (x : Int) (left : Int) (right : Int) ,
forall (PreH1 : (left < right)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (((@Zlength Int) (tails_cur)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l (0 : Int)))) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left <= right)) (PreH13 : (right <= len)) (PreH14 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH15 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH16 : (LNDSOptimalLength l i len)) (PreH17 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH18 : (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len x left right)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** (intArray.full nums numsSize l)
  ** (intArray.full ( &( "tails" ) ) numsSize tails_cur)
  ** (intArray.undef_seg ( &( "tails" ) ) numsSize 100000)
|--
  “ ((left + (Z.quot (right - left) 2)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (left + (Z.quot (right - left) 2))) ”
)

noncomputable def lengthOfLNDS_safety_wit_8_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (tails_cur : (List Int)) (i : Int) (len : Int) (x : Int) (left : Int) (right : Int) ,
forall (PreH1 : (left < right)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (((@Zlength Int) (tails_cur)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l (0 : Int)))) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left <= right)) (PreH13 : (right <= len)) (PreH14 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH15 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH16 : (LNDSOptimalLength l i len)) (PreH17 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH18 : (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len x left right)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** (intArray.full nums numsSize l)
  ** (intArray.full ( &( "tails" ) ) numsSize tails_cur)
  ** (intArray.undef_seg ( &( "tails" ) ) numsSize 100000)
|--
  “ ((left + (Z.quot (right - left) 2)) <= INT_MAX) ”

noncomputable def lengthOfLNDS_safety_wit_8_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (tails_cur : (List Int)) (i : Int) (len : Int) (x : Int) (left : Int) (right : Int) ,
forall (PreH1 : (left < right)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (((@Zlength Int) (tails_cur)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l (0 : Int)))) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left <= right)) (PreH13 : (right <= len)) (PreH14 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH15 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH16 : (LNDSOptimalLength l i len)) (PreH17 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH18 : (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len x left right)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** (intArray.full nums numsSize l)
  ** (intArray.full ( &( "tails" ) ) numsSize tails_cur)
  ** (intArray.undef_seg ( &( "tails" ) ) numsSize 100000)
|--
  “ ((INT_MIN) <= (left + (Z.quot (right - left) 2))) ”

noncomputable def lengthOfLNDS_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (tails_cur : (List Int)) (i : Int) (len : Int) (x : Int) (left : Int) (right : Int) ,
forall (PreH1 : (left < right)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (((@Zlength Int) (tails_cur)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l (0 : Int)))) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left <= right)) (PreH13 : (right <= len)) (PreH14 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH15 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH16 : (LNDSOptimalLength l i len)) (PreH17 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH18 : (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len x left right)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** (intArray.full nums numsSize l)
  ** (intArray.full ( &( "tails" ) ) numsSize tails_cur)
  ** (intArray.undef_seg ( &( "tails" ) ) numsSize 100000)
|--
  “ (((right - left) ≠ (INT_MIN)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def lengthOfLNDS_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (tails_cur : (List Int)) (i : Int) (len : Int) (x : Int) (left : Int) (right : Int) ,
forall (PreH1 : (left < right)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (((@Zlength Int) (tails_cur)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l (0 : Int)))) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left <= right)) (PreH13 : (right <= len)) (PreH14 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH15 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH16 : (LNDSOptimalLength l i len)) (PreH17 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH18 : (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len x left right)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** (intArray.full nums numsSize l)
  ** (intArray.full ( &( "tails" ) ) numsSize tails_cur)
  ** (intArray.undef_seg ( &( "tails" ) ) numsSize 100000)
|--
  “ ((right - left) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (right - left)) ”

noncomputable def lengthOfLNDS_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (tails_cur : (List Int)) (i : Int) (len : Int) (x : Int) (left : Int) (right : Int) ,
forall (PreH1 : (left < right)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (((@Zlength Int) (tails_cur)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l (0 : Int)))) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left <= right)) (PreH13 : (right <= len)) (PreH14 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH15 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH16 : (LNDSOptimalLength l i len)) (PreH17 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH18 : (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len x left right)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** (intArray.full nums numsSize l)
  ** (intArray.full ( &( "tails" ) ) numsSize tails_cur)
  ** (intArray.undef_seg ( &( "tails" ) ) numsSize 100000)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def lengthOfLNDS_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (tails_cur : (List Int)) (i : Int) (len : Int) (x : Int) (left : Int) (right : Int) (mid : Int) ,
forall (PreH1 : ((Znth mid tails_cur (0 : Int)) <= x)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (((@Zlength Int) (tails_cur)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l (0 : Int)))) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left < right)) (PreH13 : (right <= len)) (PreH14 : (left <= mid)) (PreH15 : (mid < right)) (PreH16 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH17 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH18 : (LNDSOptimalLength l i len)) (PreH19 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH20 : (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len x left right)) ,
  (intArray.full ( &( "tails" ) ) numsSize tails_cur)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** (intArray.full nums numsSize l)
  ** (intArray.undef_seg ( &( "tails" ) ) numsSize 100000)
|--
  “ ((mid + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (mid + 1)) ”

noncomputable def lengthOfLNDS_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (tails_cur : (List Int)) (i : Int) (len : Int) (x : Int) (left : Int) (right : Int) (mid : Int) ,
forall (PreH1 : ((Znth mid tails_cur (0 : Int)) <= x)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (((@Zlength Int) (tails_cur)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l (0 : Int)))) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left < right)) (PreH13 : (right <= len)) (PreH14 : (left <= mid)) (PreH15 : (mid < right)) (PreH16 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH17 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH18 : (LNDSOptimalLength l i len)) (PreH19 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH20 : (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len x left right)) ,
  (intArray.full ( &( "tails" ) ) numsSize tails_cur)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** (intArray.full nums numsSize l)
  ** (intArray.undef_seg ( &( "tails" ) ) numsSize 100000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def lengthOfLNDS_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (tails_old : (List Int)) (i : Int) (len : Int) (x : Int) (left : Int) (right : Int) ,
forall (PreH1 : (left = len)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (((@Zlength Int) (tails_old)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l (0 : Int)))) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left <= len)) (PreH13 : (right = left)) (PreH14 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_old)) len)) (PreH15 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_old)) len)) (PreH16 : (LNDSOptimalLength l i len)) (PreH17 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_old)) len)) (PreH18 : (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_old)) len x left left)) ,
  ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** (intArray.full nums numsSize l)
  ** (intArray.full ( &( "tails" ) ) numsSize (((@sublist Int) ((0 : Int)) (left) (tails_old)) ++ (x :: ((@sublist Int) ((left + 1)) (numsSize) (tails_old)))))
  ** (intArray.undef_seg ( &( "tails" ) ) numsSize 100000)
|--
  “ ((len + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (len + 1)) ”

noncomputable def lengthOfLNDS_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (tails_old : (List Int)) (i : Int) (len : Int) (x : Int) (left : Int) (right : Int) ,
forall (PreH1 : (left = len)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (((@Zlength Int) (tails_old)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l (0 : Int)))) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left <= len)) (PreH13 : (right = left)) (PreH14 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_old)) len)) (PreH15 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_old)) len)) (PreH16 : (LNDSOptimalLength l i len)) (PreH17 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_old)) len)) (PreH18 : (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_old)) len x left left)) ,
  ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** (intArray.full nums numsSize l)
  ** (intArray.full ( &( "tails" ) ) numsSize (((@sublist Int) ((0 : Int)) (left) (tails_old)) ++ (x :: ((@sublist Int) ((left + 1)) (numsSize) (tails_old)))))
  ** (intArray.undef_seg ( &( "tails" ) ) numsSize 100000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def lengthOfLNDS_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (tails_cur : (List Int)) (i : Int) (len : Int) (x : Int) (left : Int) (right : Int) ,
forall (PreH1 : ((0 : Int) <= numsSize)) (PreH2 : (numsSize <= 100000)) (PreH3 : (((@Zlength Int) (l)) = numsSize)) (PreH4 : (((@Zlength Int) (tails_cur)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((0 : Int) <= len)) (PreH8 : (len <= (i + 1))) (PreH9 : (x = (Znth i l (0 : Int)))) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= len)) (PreH12 : (right = left)) (PreH13 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH14 : (LNDTailsRealizability l (i + 1) ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH15 : (LNDSOptimalLength l (i + 1) len)) (PreH16 : (LNDTailsMinimality l (i + 1) ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) ,
  ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (intArray.full nums numsSize l)
  ** (intArray.full ( &( "tails" ) ) numsSize tails_cur)
  ** (intArray.undef_seg ( &( "tails" ) ) numsSize 100000)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def lengthOfLNDS_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (tails_cur : (List Int)) (i : Int) (len : Int) (x : Int) (left : Int) (right : Int) ,
forall (PreH1 : ((0 : Int) <= numsSize)) (PreH2 : (numsSize <= 100000)) (PreH3 : (((@Zlength Int) (l)) = numsSize)) (PreH4 : (((@Zlength Int) (tails_cur)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((0 : Int) <= len)) (PreH8 : (len <= (i + 1))) (PreH9 : (x = (Znth i l (0 : Int)))) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= len)) (PreH12 : (right = left)) (PreH13 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH14 : (LNDTailsRealizability l (i + 1) ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH15 : (LNDSOptimalLength l (i + 1) len)) (PreH16 : (LNDTailsMinimality l (i + 1) ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) ,
  ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (intArray.full nums numsSize l)
  ** (intArray.full ( &( "tails" ) ) numsSize tails_cur)
  ** (intArray.undef_seg ( &( "tails" ) ) numsSize 100000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def lengthOfLNDS_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (nums : Int) (numsSize : Int) ,
forall (PreH1 : ((0 : Int) <= numsSize)) (PreH2 : (numsSize <= 100000)) (PreH3 : (((@Zlength Int) (l)) = numsSize)) ,
  (intArray.undef_full ( &( "tails" ) ) 100000)
  ** (intArray.full nums numsSize l)
|--
  EX initialized : (List Int),
  “ ((0 : Int) <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= numsSize) ” &&
  “ (((@Zlength Int) (initialized)) = (0 : Int)) ”
  &&  (intArray.full nums numsSize l)
  ** (intArray.seg ( &( "tails" ) ) (0 : Int) (0 : Int) initialized)
  ** (intArray.undef_seg ( &( "tails" ) ) (0 : Int) 100000)
) ∨
(
forall (l : (List Int)) (numsSize : Int) ,
forall (PreH1 : ((0 : Int) <= numsSize)) (PreH2 : (numsSize <= 100000)) (PreH3 : (((@Zlength Int) (l)) = numsSize)) ,
  TT && emp 
|--
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ”
  &&  emp
)

noncomputable def lengthOfLNDS_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) ,
forall (PreH1 : ((0 : Int) <= numsSize)) (PreH2 : (numsSize <= 100000)) (PreH3 : (((@Zlength Int) (l)) = numsSize)) ,
  (((@Zlength Int) ((@List.nil Int))) = (0 : Int))

noncomputable def lengthOfLNDS_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (nums : Int) (numsSize : Int) (initialized : (List Int)) (fill : Int) ,
forall (PreH1 : (fill < numsSize)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : ((0 : Int) <= fill)) (PreH6 : (fill <= numsSize)) (PreH7 : (((@Zlength Int) (initialized)) = fill)) ,
  (intArray.seg ( &( "tails" ) ) (0 : Int) (fill + 1) (initialized ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "tails" ) ) (fill + 1) 100000)
  ** (intArray.full nums numsSize l)
|--
  EX initialized_2 : (List Int),
  “ ((0 : Int) <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ ((0 : Int) <= (fill + 1)) ” &&
  “ ((fill + 1) <= numsSize) ” &&
  “ (((@Zlength Int) (initialized_2)) = (fill + 1)) ”
  &&  (intArray.full nums numsSize l)
  ** (intArray.seg ( &( "tails" ) ) (0 : Int) (fill + 1) initialized_2)
  ** (intArray.undef_seg ( &( "tails" ) ) (fill + 1) 100000)
) ∨
(
forall (l : (List Int)) (numsSize : Int) (initialized : (List Int)) (fill : Int) ,
forall (PreH1 : (fill < numsSize)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : ((0 : Int) <= fill)) (PreH6 : (fill <= numsSize)) (PreH7 : (((@Zlength Int) (initialized)) = fill)) ,
  TT && emp 
|--
  “ (((@Zlength Int) ((initialized ++ ((0 : Int) :: (@List.nil Int))))) = (fill + 1)) ”
  &&  emp
)

noncomputable def lengthOfLNDS_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) (initialized : (List Int)) (fill : Int) ,
forall (PreH1 : (fill < numsSize)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : ((0 : Int) <= fill)) (PreH6 : (fill <= numsSize)) (PreH7 : (((@Zlength Int) (initialized)) = fill)) ,
  (((@Zlength Int) ((initialized ++ ((0 : Int) :: (@List.nil Int))))) = (fill + 1))

noncomputable def lengthOfLNDS_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (nums : Int) (numsSize : Int) (initialized : (List Int)) (fill : Int) ,
forall (PreH1 : (fill >= numsSize)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : ((0 : Int) <= fill)) (PreH6 : (fill <= numsSize)) (PreH7 : (((@Zlength Int) (initialized)) = fill)) ,
  (intArray.full nums numsSize l)
  ** (intArray.seg ( &( "tails" ) ) (0 : Int) fill initialized)
  ** (intArray.undef_seg ( &( "tails" ) ) fill 100000)
|--
  EX tails_cur : (List Int),
  “ ((0 : Int) <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ (((@Zlength Int) (tails_cur)) = numsSize) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= numsSize) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) ((0 : Int)) (tails_cur)) (0 : Int)) ” &&
  “ (LNDTailsRealizability l (0 : Int) ((@sublist Int) ((0 : Int)) ((0 : Int)) (tails_cur)) (0 : Int)) ” &&
  “ (LNDSOptimalLength l (0 : Int) (0 : Int)) ” &&
  “ (LNDTailsMinimality l (0 : Int) ((@sublist Int) ((0 : Int)) ((0 : Int)) (tails_cur)) (0 : Int)) ”
  &&  (intArray.full nums numsSize l)
  ** (intArray.full ( &( "tails" ) ) numsSize tails_cur)
  ** (intArray.undef_seg ( &( "tails" ) ) numsSize 100000)
) ∨
(
forall (l : (List Int)) (numsSize : Int) (initialized : (List Int)) (fill : Int) ,
forall (PreH1 : (fill >= numsSize)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : ((0 : Int) <= fill)) (PreH6 : (fill <= numsSize)) (PreH7 : (((@Zlength Int) (initialized)) = fill)) ,
  TT && emp 
|--
  “ (LNDTailsMinimality l (0 : Int) ((@sublist Int) ((0 : Int)) ((0 : Int)) (initialized)) (0 : Int)) ” &&
  “ (LNDSOptimalLength l (0 : Int) (0 : Int)) ” &&
  “ (LNDTailsRealizability l (0 : Int) ((@sublist Int) ((0 : Int)) ((0 : Int)) (initialized)) (0 : Int)) ” &&
  “ (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) ((0 : Int)) (initialized)) (0 : Int)) ”
  &&  emp
)

noncomputable def lengthOfLNDS_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) (initialized : (List Int)) (fill : Int) ,
forall (PreH1 : (fill >= numsSize)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : ((0 : Int) <= fill)) (PreH6 : (fill <= numsSize)) (PreH7 : (((@Zlength Int) (initialized)) = fill)) ,
  (LNDTailsMinimality l (0 : Int) ((@sublist Int) ((0 : Int)) ((0 : Int)) (initialized)) (0 : Int))

noncomputable def lengthOfLNDS_entail_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) (initialized : (List Int)) (fill : Int) ,
forall (PreH1 : (fill >= numsSize)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : ((0 : Int) <= fill)) (PreH6 : (fill <= numsSize)) (PreH7 : (((@Zlength Int) (initialized)) = fill)) ,
  (LNDSOptimalLength l (0 : Int) (0 : Int))

noncomputable def lengthOfLNDS_entail_wit_3_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) (initialized : (List Int)) (fill : Int) ,
forall (PreH1 : (fill >= numsSize)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : ((0 : Int) <= fill)) (PreH6 : (fill <= numsSize)) (PreH7 : (((@Zlength Int) (initialized)) = fill)) ,
  (LNDTailsRealizability l (0 : Int) ((@sublist Int) ((0 : Int)) ((0 : Int)) (initialized)) (0 : Int))

noncomputable def lengthOfLNDS_entail_wit_3_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) (initialized : (List Int)) (fill : Int) ,
forall (PreH1 : (fill >= numsSize)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : ((0 : Int) <= fill)) (PreH6 : (fill <= numsSize)) (PreH7 : (((@Zlength Int) (initialized)) = fill)) ,
  (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) ((0 : Int)) (initialized)) (0 : Int))

noncomputable def lengthOfLNDS_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (nums : Int) (numsSize : Int) (tails_cur : (List Int)) (i : Int) (len : Int) ,
forall (PreH1 : (i < numsSize)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (((@Zlength Int) (tails_cur)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= numsSize)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= i)) (PreH10 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH11 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH12 : (LNDSOptimalLength l i len)) (PreH13 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) ,
  (intArray.full nums numsSize l)
  ** (intArray.full ( &( "tails" ) ) numsSize tails_cur)
  ** (intArray.undef_seg ( &( "tails" ) ) numsSize 100000)
|--
  EX tails_cur_2 : (List Int),
  “ ((0 : Int) <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ (((@Zlength Int) (tails_cur_2)) = numsSize) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= i) ” &&
  “ ((Znth i l (0 : Int)) = (Znth i l (0 : Int))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= len) ” &&
  “ (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_cur_2)) len) ” &&
  “ (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_cur_2)) len) ” &&
  “ (LNDSOptimalLength l i len) ” &&
  “ (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_cur_2)) len) ” &&
  “ (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_cur_2)) len (Znth i l (0 : Int)) (0 : Int) len) ”
  &&  (intArray.full nums numsSize l)
  ** (intArray.full ( &( "tails" ) ) numsSize tails_cur_2)
  ** (intArray.undef_seg ( &( "tails" ) ) numsSize 100000)
) ∨
(
forall (l : (List Int)) (numsSize : Int) (tails_cur : (List Int)) (i : Int) (len : Int) ,
forall (PreH1 : (i < numsSize)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (((@Zlength Int) (tails_cur)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= numsSize)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= i)) (PreH10 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH11 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH12 : (LNDSOptimalLength l i len)) (PreH13 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) ,
  TT && emp 
|--
  “ (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len (Znth i l (0 : Int)) (0 : Int) len) ”
  &&  emp
)

noncomputable def lengthOfLNDS_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) (tails_cur : (List Int)) (i : Int) (len : Int) ,
forall (PreH1 : (i < numsSize)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (((@Zlength Int) (tails_cur)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= numsSize)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= i)) (PreH10 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH11 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH12 : (LNDSOptimalLength l i len)) (PreH13 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) ,
  (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len (Znth i l (0 : Int)) (0 : Int) len)

noncomputable def lengthOfLNDS_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (nums : Int) (numsSize : Int) (tails_cur : (List Int)) (i : Int) (len : Int) (x : Int) (left : Int) (right : Int) ,
forall (PreH1 : (left < right)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (((@Zlength Int) (tails_cur)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l (0 : Int)))) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left <= right)) (PreH13 : (right <= len)) (PreH14 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH15 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH16 : (LNDSOptimalLength l i len)) (PreH17 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH18 : (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len x left right)) ,
  (intArray.full nums numsSize l)
  ** (intArray.full ( &( "tails" ) ) numsSize tails_cur)
  ** (intArray.undef_seg ( &( "tails" ) ) numsSize 100000)
|--
  EX tails_cur_2 : (List Int),
  “ ((0 : Int) <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ (((@Zlength Int) (tails_cur_2)) = numsSize) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= i) ” &&
  “ (x = (Znth i l (0 : Int))) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < right) ” &&
  “ (right <= len) ” &&
  “ (left <= (left + (Z.quot (right - left) 2))) ” &&
  “ ((left + (Z.quot (right - left) 2)) < right) ” &&
  “ (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_cur_2)) len) ” &&
  “ (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_cur_2)) len) ” &&
  “ (LNDSOptimalLength l i len) ” &&
  “ (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_cur_2)) len) ” &&
  “ (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_cur_2)) len x left right) ”
  &&  (intArray.full nums numsSize l)
  ** (intArray.full ( &( "tails" ) ) numsSize tails_cur_2)
  ** (intArray.undef_seg ( &( "tails" ) ) numsSize 100000)
) ∨
(
forall (l : (List Int)) (numsSize : Int) (tails_cur : (List Int)) (i : Int) (len : Int) (x : Int) (left : Int) (right : Int) ,
forall (PreH1 : (left < right)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (((@Zlength Int) (tails_cur)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l (0 : Int)))) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left <= right)) (PreH13 : (right <= len)) (PreH14 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH15 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH16 : (LNDSOptimalLength l i len)) (PreH17 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH18 : (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len x left right)) ,
  TT && emp 
|--
  “ ((left + (Z.quot (right - left) 2)) < right) ” &&
  “ (left <= (left + (Z.quot (right - left) 2))) ”
  &&  emp
)

noncomputable def lengthOfLNDS_entail_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) (tails_cur : (List Int)) (i : Int) (len : Int) (x : Int) (left : Int) (right : Int) ,
forall (PreH1 : (left < right)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (((@Zlength Int) (tails_cur)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l (0 : Int)))) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left <= right)) (PreH13 : (right <= len)) (PreH14 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH15 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH16 : (LNDSOptimalLength l i len)) (PreH17 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH18 : (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len x left right)) ,
  ((left + (Z.quot (right - left) 2)) < right)

noncomputable def lengthOfLNDS_entail_wit_5_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) (tails_cur : (List Int)) (i : Int) (len : Int) (x : Int) (left : Int) (right : Int) ,
forall (PreH1 : (left < right)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (((@Zlength Int) (tails_cur)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l (0 : Int)))) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left <= right)) (PreH13 : (right <= len)) (PreH14 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH15 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH16 : (LNDSOptimalLength l i len)) (PreH17 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH18 : (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len x left right)) ,
  (left <= (left + (Z.quot (right - left) 2)))

noncomputable def lengthOfLNDS_entail_wit_6_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (nums : Int) (numsSize : Int) (tails_cur : (List Int)) (i : Int) (len : Int) (x : Int) (left : Int) (right : Int) (mid : Int) ,
forall (PreH1 : ((Znth mid tails_cur (0 : Int)) <= x)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (((@Zlength Int) (tails_cur)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l (0 : Int)))) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left < right)) (PreH13 : (right <= len)) (PreH14 : (left <= mid)) (PreH15 : (mid < right)) (PreH16 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH17 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH18 : (LNDSOptimalLength l i len)) (PreH19 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH20 : (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len x left right)) ,
  (intArray.full ( &( "tails" ) ) numsSize tails_cur)
  ** (intArray.full nums numsSize l)
  ** (intArray.undef_seg ( &( "tails" ) ) numsSize 100000)
|--
  EX tails_cur_2 : (List Int),
  “ ((0 : Int) <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ (((@Zlength Int) (tails_cur_2)) = numsSize) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= i) ” &&
  “ (x = (Znth i l (0 : Int))) ” &&
  “ ((0 : Int) <= (mid + 1)) ” &&
  “ ((mid + 1) <= right) ” &&
  “ (right <= len) ” &&
  “ (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_cur_2)) len) ” &&
  “ (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_cur_2)) len) ” &&
  “ (LNDSOptimalLength l i len) ” &&
  “ (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_cur_2)) len) ” &&
  “ (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_cur_2)) len x (mid + 1) right) ”
  &&  (intArray.full nums numsSize l)
  ** (intArray.full ( &( "tails" ) ) numsSize tails_cur_2)
  ** (intArray.undef_seg ( &( "tails" ) ) numsSize 100000)
) ∨
(
forall (l : (List Int)) (numsSize : Int) (tails_cur : (List Int)) (i : Int) (len : Int) (x : Int) (left : Int) (right : Int) (mid : Int) ,
forall (PreH1 : ((Znth mid tails_cur (0 : Int)) <= x)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (((@Zlength Int) (tails_cur)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l (0 : Int)))) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left < right)) (PreH13 : (right <= len)) (PreH14 : (left <= mid)) (PreH15 : (mid < right)) (PreH16 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH17 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH18 : (LNDSOptimalLength l i len)) (PreH19 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH20 : (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len x left right)) ,
  TT && emp 
|--
  “ (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len x (mid + 1) right) ”
  &&  emp
)

noncomputable def lengthOfLNDS_entail_wit_6_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) (tails_cur : (List Int)) (i : Int) (len : Int) (x : Int) (left : Int) (right : Int) (mid : Int) ,
forall (PreH1 : ((Znth mid tails_cur (0 : Int)) <= x)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (((@Zlength Int) (tails_cur)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l (0 : Int)))) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left < right)) (PreH13 : (right <= len)) (PreH14 : (left <= mid)) (PreH15 : (mid < right)) (PreH16 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH17 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH18 : (LNDSOptimalLength l i len)) (PreH19 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH20 : (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len x left right)) ,
  (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len x (mid + 1) right)

noncomputable def lengthOfLNDS_entail_wit_6_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (nums : Int) (numsSize : Int) (tails_cur : (List Int)) (i : Int) (len : Int) (x : Int) (left : Int) (right : Int) (mid : Int) ,
forall (PreH1 : ((Znth mid tails_cur (0 : Int)) > x)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (((@Zlength Int) (tails_cur)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l (0 : Int)))) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left < right)) (PreH13 : (right <= len)) (PreH14 : (left <= mid)) (PreH15 : (mid < right)) (PreH16 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH17 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH18 : (LNDSOptimalLength l i len)) (PreH19 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH20 : (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len x left right)) ,
  (intArray.full ( &( "tails" ) ) numsSize tails_cur)
  ** (intArray.full nums numsSize l)
  ** (intArray.undef_seg ( &( "tails" ) ) numsSize 100000)
|--
  EX tails_cur_2 : (List Int),
  “ ((0 : Int) <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ (((@Zlength Int) (tails_cur_2)) = numsSize) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= i) ” &&
  “ (x = (Znth i l (0 : Int))) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= mid) ” &&
  “ (mid <= len) ” &&
  “ (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_cur_2)) len) ” &&
  “ (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_cur_2)) len) ” &&
  “ (LNDSOptimalLength l i len) ” &&
  “ (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_cur_2)) len) ” &&
  “ (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_cur_2)) len x left mid) ”
  &&  (intArray.full nums numsSize l)
  ** (intArray.full ( &( "tails" ) ) numsSize tails_cur_2)
  ** (intArray.undef_seg ( &( "tails" ) ) numsSize 100000)
) ∨
(
forall (l : (List Int)) (numsSize : Int) (tails_cur : (List Int)) (i : Int) (len : Int) (x : Int) (left : Int) (right : Int) (mid : Int) ,
forall (PreH1 : ((Znth mid tails_cur (0 : Int)) > x)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (((@Zlength Int) (tails_cur)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l (0 : Int)))) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left < right)) (PreH13 : (right <= len)) (PreH14 : (left <= mid)) (PreH15 : (mid < right)) (PreH16 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH17 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH18 : (LNDSOptimalLength l i len)) (PreH19 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH20 : (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len x left right)) ,
  TT && emp 
|--
  “ (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len x left mid) ”
  &&  emp
)

noncomputable def lengthOfLNDS_entail_wit_6_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) (tails_cur : (List Int)) (i : Int) (len : Int) (x : Int) (left : Int) (right : Int) (mid : Int) ,
forall (PreH1 : ((Znth mid tails_cur (0 : Int)) > x)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (((@Zlength Int) (tails_cur)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l (0 : Int)))) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left < right)) (PreH13 : (right <= len)) (PreH14 : (left <= mid)) (PreH15 : (mid < right)) (PreH16 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH17 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH18 : (LNDSOptimalLength l i len)) (PreH19 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH20 : (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len x left right)) ,
  (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len x left mid)

noncomputable def lengthOfLNDS_entail_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (nums : Int) (numsSize : Int) (tails_cur : (List Int)) (i : Int) (len : Int) (x : Int) (left : Int) (right : Int) ,
forall (PreH1 : (left >= right)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (((@Zlength Int) (tails_cur)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l (0 : Int)))) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left <= right)) (PreH13 : (right <= len)) (PreH14 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH15 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH16 : (LNDSOptimalLength l i len)) (PreH17 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH18 : (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len x left right)) ,
  (intArray.full ( &( "tails" ) ) numsSize ((@replace_Znth Int) (left) (x) (tails_cur)))
  ** (intArray.full nums numsSize l)
  ** (intArray.undef_seg ( &( "tails" ) ) numsSize 100000)
|--
  EX tails_old : (List Int),
  “ ((0 : Int) <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ (((@Zlength Int) (tails_old)) = numsSize) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= i) ” &&
  “ (x = (Znth i l (0 : Int))) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= len) ” &&
  “ (right = left) ” &&
  “ (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_old)) len) ” &&
  “ (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_old)) len) ” &&
  “ (LNDSOptimalLength l i len) ” &&
  “ (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_old)) len) ” &&
  “ (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_old)) len x left left) ”
  &&  (intArray.full nums numsSize l)
  ** (intArray.full ( &( "tails" ) ) numsSize (((@sublist Int) ((0 : Int)) (left) (tails_old)) ++ (x :: ((@sublist Int) ((left + 1)) (numsSize) (tails_old)))))
  ** (intArray.undef_seg ( &( "tails" ) ) numsSize 100000)
) ∨
(
forall (l : (List Int)) (numsSize : Int) (tails_cur : (List Int)) (i : Int) (len : Int) (x : Int) (left : Int) (right : Int) ,
forall (PreH1 : (left >= right)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (((@Zlength Int) (tails_cur)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l (0 : Int)))) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left <= right)) (PreH13 : (right <= len)) (PreH14 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH15 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH16 : (LNDSOptimalLength l i len)) (PreH17 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH18 : (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len x left right)) ,
  TT && emp 
|--
  “ (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (l)) len x left left) ” &&
  “ (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (l)) len) ” &&
  “ (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (l)) len) ” &&
  “ (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (l)) len) ” &&
  “ (((@replace_Znth Int) (left) (x) (tails_cur)) = (((@sublist Int) ((0 : Int)) (left) (l)) ++ (x :: ((@sublist Int) ((left + 1)) (numsSize) (l))))) ”
  &&  emp
)

noncomputable def lengthOfLNDS_entail_wit_7_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) (tails_cur : (List Int)) (i : Int) (len : Int) (x : Int) (left : Int) (right : Int) ,
forall (PreH1 : (left >= right)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (((@Zlength Int) (tails_cur)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l (0 : Int)))) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left <= right)) (PreH13 : (right <= len)) (PreH14 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH15 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH16 : (LNDSOptimalLength l i len)) (PreH17 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH18 : (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len x left right)) ,
  (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (l)) len x left left)

noncomputable def lengthOfLNDS_entail_wit_7_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) (tails_cur : (List Int)) (i : Int) (len : Int) (x : Int) (left : Int) (right : Int) ,
forall (PreH1 : (left >= right)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (((@Zlength Int) (tails_cur)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l (0 : Int)))) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left <= right)) (PreH13 : (right <= len)) (PreH14 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH15 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH16 : (LNDSOptimalLength l i len)) (PreH17 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH18 : (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len x left right)) ,
  (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (l)) len)

noncomputable def lengthOfLNDS_entail_wit_7_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) (tails_cur : (List Int)) (i : Int) (len : Int) (x : Int) (left : Int) (right : Int) ,
forall (PreH1 : (left >= right)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (((@Zlength Int) (tails_cur)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l (0 : Int)))) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left <= right)) (PreH13 : (right <= len)) (PreH14 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH15 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH16 : (LNDSOptimalLength l i len)) (PreH17 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH18 : (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len x left right)) ,
  (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (l)) len)

noncomputable def lengthOfLNDS_entail_wit_7_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) (tails_cur : (List Int)) (i : Int) (len : Int) (x : Int) (left : Int) (right : Int) ,
forall (PreH1 : (left >= right)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (((@Zlength Int) (tails_cur)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l (0 : Int)))) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left <= right)) (PreH13 : (right <= len)) (PreH14 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH15 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH16 : (LNDSOptimalLength l i len)) (PreH17 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH18 : (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len x left right)) ,
  (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (l)) len)

noncomputable def lengthOfLNDS_entail_wit_7_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) (tails_cur : (List Int)) (i : Int) (len : Int) (x : Int) (left : Int) (right : Int) ,
forall (PreH1 : (left >= right)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (((@Zlength Int) (tails_cur)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l (0 : Int)))) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left <= right)) (PreH13 : (right <= len)) (PreH14 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH15 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH16 : (LNDSOptimalLength l i len)) (PreH17 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH18 : (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len x left right)) ,
  (((@replace_Znth Int) (left) (x) (tails_cur)) = (((@sublist Int) ((0 : Int)) (left) (l)) ++ (x :: ((@sublist Int) ((left + 1)) (numsSize) (l)))))

noncomputable def lengthOfLNDS_entail_wit_8_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (nums : Int) (numsSize : Int) (tails_old : (List Int)) (i : Int) (len : Int) (x : Int) (left : Int) (right : Int) ,
forall (PreH1 : (left = len)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (((@Zlength Int) (tails_old)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l (0 : Int)))) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left <= len)) (PreH13 : (right = left)) (PreH14 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_old)) len)) (PreH15 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_old)) len)) (PreH16 : (LNDSOptimalLength l i len)) (PreH17 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_old)) len)) (PreH18 : (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_old)) len x left left)) ,
  (intArray.full nums numsSize l)
  ** (intArray.full ( &( "tails" ) ) numsSize (((@sublist Int) ((0 : Int)) (left) (tails_old)) ++ (x :: ((@sublist Int) ((left + 1)) (numsSize) (tails_old)))))
  ** (intArray.undef_seg ( &( "tails" ) ) numsSize 100000)
|--
  EX tails_cur : (List Int),
  “ ((0 : Int) <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ (((@Zlength Int) (tails_cur)) = numsSize) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((0 : Int) <= (len + 1)) ” &&
  “ ((len + 1) <= (i + 1)) ” &&
  “ (x = (Znth i l (0 : Int))) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= (len + 1)) ” &&
  “ (right = left) ” &&
  “ (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) ((len + 1)) (tails_cur)) (len + 1)) ” &&
  “ (LNDTailsRealizability l (i + 1) ((@sublist Int) ((0 : Int)) ((len + 1)) (tails_cur)) (len + 1)) ” &&
  “ (LNDSOptimalLength l (i + 1) (len + 1)) ” &&
  “ (LNDTailsMinimality l (i + 1) ((@sublist Int) ((0 : Int)) ((len + 1)) (tails_cur)) (len + 1)) ”
  &&  (intArray.full nums numsSize l)
  ** (intArray.full ( &( "tails" ) ) numsSize tails_cur)
  ** (intArray.undef_seg ( &( "tails" ) ) numsSize 100000)
) ∨
(
forall (l : (List Int)) (numsSize : Int) (tails_old : (List Int)) (i : Int) (len : Int) (x : Int) (left : Int) (right : Int) ,
forall (PreH1 : (left = len)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (((@Zlength Int) (tails_old)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l (0 : Int)))) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left <= len)) (PreH13 : (right = left)) (PreH14 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_old)) len)) (PreH15 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_old)) len)) (PreH16 : (LNDSOptimalLength l i len)) (PreH17 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_old)) len)) (PreH18 : (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_old)) len x left left)) ,
  TT && emp 
|--
  “ (LNDTailsMinimality l (i + 1) ((@sublist Int) ((0 : Int)) ((len + 1)) ((((@sublist Int) ((0 : Int)) (len) (tails_old)) ++ (x :: ((@sublist Int) ((len + 1)) (numsSize) (tails_old)))))) (len + 1)) ” &&
  “ (LNDSOptimalLength l (i + 1) (len + 1)) ” &&
  “ (LNDTailsRealizability l (i + 1) ((@sublist Int) ((0 : Int)) ((len + 1)) ((((@sublist Int) ((0 : Int)) (len) (tails_old)) ++ (x :: ((@sublist Int) ((len + 1)) (numsSize) (tails_old)))))) (len + 1)) ” &&
  “ (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) ((len + 1)) ((((@sublist Int) ((0 : Int)) (len) (tails_old)) ++ (x :: ((@sublist Int) ((len + 1)) (numsSize) (tails_old)))))) (len + 1)) ” &&
  “ (((@Zlength Int) ((((@sublist Int) ((0 : Int)) (len) (tails_old)) ++ (x :: ((@sublist Int) ((len + 1)) (numsSize) (tails_old)))))) = numsSize) ”
  &&  emp
)

noncomputable def lengthOfLNDS_entail_wit_8_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) (tails_old : (List Int)) (i : Int) (len : Int) (x : Int) (left : Int) (right : Int) ,
forall (PreH1 : (left = len)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (((@Zlength Int) (tails_old)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l (0 : Int)))) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left <= len)) (PreH13 : (right = left)) (PreH14 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_old)) len)) (PreH15 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_old)) len)) (PreH16 : (LNDSOptimalLength l i len)) (PreH17 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_old)) len)) (PreH18 : (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_old)) len x left left)) ,
  (LNDTailsMinimality l (i + 1) ((@sublist Int) ((0 : Int)) ((len + 1)) ((((@sublist Int) ((0 : Int)) (len) (tails_old)) ++ (x :: ((@sublist Int) ((len + 1)) (numsSize) (tails_old)))))) (len + 1))

noncomputable def lengthOfLNDS_entail_wit_8_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) (tails_old : (List Int)) (i : Int) (len : Int) (x : Int) (left : Int) (right : Int) ,
forall (PreH1 : (left = len)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (((@Zlength Int) (tails_old)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l (0 : Int)))) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left <= len)) (PreH13 : (right = left)) (PreH14 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_old)) len)) (PreH15 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_old)) len)) (PreH16 : (LNDSOptimalLength l i len)) (PreH17 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_old)) len)) (PreH18 : (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_old)) len x left left)) ,
  (LNDSOptimalLength l (i + 1) (len + 1))

noncomputable def lengthOfLNDS_entail_wit_8_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) (tails_old : (List Int)) (i : Int) (len : Int) (x : Int) (left : Int) (right : Int) ,
forall (PreH1 : (left = len)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (((@Zlength Int) (tails_old)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l (0 : Int)))) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left <= len)) (PreH13 : (right = left)) (PreH14 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_old)) len)) (PreH15 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_old)) len)) (PreH16 : (LNDSOptimalLength l i len)) (PreH17 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_old)) len)) (PreH18 : (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_old)) len x left left)) ,
  (LNDTailsRealizability l (i + 1) ((@sublist Int) ((0 : Int)) ((len + 1)) ((((@sublist Int) ((0 : Int)) (len) (tails_old)) ++ (x :: ((@sublist Int) ((len + 1)) (numsSize) (tails_old)))))) (len + 1))

noncomputable def lengthOfLNDS_entail_wit_8_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) (tails_old : (List Int)) (i : Int) (len : Int) (x : Int) (left : Int) (right : Int) ,
forall (PreH1 : (left = len)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (((@Zlength Int) (tails_old)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l (0 : Int)))) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left <= len)) (PreH13 : (right = left)) (PreH14 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_old)) len)) (PreH15 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_old)) len)) (PreH16 : (LNDSOptimalLength l i len)) (PreH17 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_old)) len)) (PreH18 : (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_old)) len x left left)) ,
  (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) ((len + 1)) ((((@sublist Int) ((0 : Int)) (len) (tails_old)) ++ (x :: ((@sublist Int) ((len + 1)) (numsSize) (tails_old)))))) (len + 1))

noncomputable def lengthOfLNDS_entail_wit_8_1_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) (tails_old : (List Int)) (i : Int) (len : Int) (x : Int) (left : Int) (right : Int) ,
forall (PreH1 : (left = len)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (((@Zlength Int) (tails_old)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l (0 : Int)))) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left <= len)) (PreH13 : (right = left)) (PreH14 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_old)) len)) (PreH15 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_old)) len)) (PreH16 : (LNDSOptimalLength l i len)) (PreH17 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_old)) len)) (PreH18 : (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_old)) len x left left)) ,
  (((@Zlength Int) ((((@sublist Int) ((0 : Int)) (len) (tails_old)) ++ (x :: ((@sublist Int) ((len + 1)) (numsSize) (tails_old)))))) = numsSize)

noncomputable def lengthOfLNDS_entail_wit_8_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (nums : Int) (numsSize : Int) (tails_old : (List Int)) (i : Int) (len : Int) (x : Int) (left : Int) (right : Int) ,
forall (PreH1 : (left ≠ len)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (((@Zlength Int) (tails_old)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l (0 : Int)))) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left <= len)) (PreH13 : (right = left)) (PreH14 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_old)) len)) (PreH15 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_old)) len)) (PreH16 : (LNDSOptimalLength l i len)) (PreH17 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_old)) len)) (PreH18 : (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_old)) len x left left)) ,
  (intArray.full nums numsSize l)
  ** (intArray.full ( &( "tails" ) ) numsSize (((@sublist Int) ((0 : Int)) (left) (tails_old)) ++ (x :: ((@sublist Int) ((left + 1)) (numsSize) (tails_old)))))
  ** (intArray.undef_seg ( &( "tails" ) ) numsSize 100000)
|--
  EX tails_cur : (List Int),
  “ ((0 : Int) <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ (((@Zlength Int) (tails_cur)) = numsSize) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= (i + 1)) ” &&
  “ (x = (Znth i l (0 : Int))) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= len) ” &&
  “ (right = left) ” &&
  “ (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len) ” &&
  “ (LNDTailsRealizability l (i + 1) ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len) ” &&
  “ (LNDSOptimalLength l (i + 1) len) ” &&
  “ (LNDTailsMinimality l (i + 1) ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len) ”
  &&  (intArray.full nums numsSize l)
  ** (intArray.full ( &( "tails" ) ) numsSize tails_cur)
  ** (intArray.undef_seg ( &( "tails" ) ) numsSize 100000)
) ∨
(
forall (l : (List Int)) (numsSize : Int) (tails_old : (List Int)) (i : Int) (len : Int) (x : Int) (left : Int) (right : Int) ,
forall (PreH1 : (left ≠ len)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (((@Zlength Int) (tails_old)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l (0 : Int)))) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left <= len)) (PreH13 : (right = left)) (PreH14 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_old)) len)) (PreH15 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_old)) len)) (PreH16 : (LNDSOptimalLength l i len)) (PreH17 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_old)) len)) (PreH18 : (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_old)) len x left left)) ,
  TT && emp 
|--
  “ (LNDTailsMinimality l (i + 1) ((@sublist Int) ((0 : Int)) (len) ((((@sublist Int) ((0 : Int)) (left) (tails_old)) ++ (x :: ((@sublist Int) ((left + 1)) (numsSize) (tails_old)))))) len) ” &&
  “ (LNDSOptimalLength l (i + 1) len) ” &&
  “ (LNDTailsRealizability l (i + 1) ((@sublist Int) ((0 : Int)) (len) ((((@sublist Int) ((0 : Int)) (left) (tails_old)) ++ (x :: ((@sublist Int) ((left + 1)) (numsSize) (tails_old)))))) len) ” &&
  “ (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) ((((@sublist Int) ((0 : Int)) (left) (tails_old)) ++ (x :: ((@sublist Int) ((left + 1)) (numsSize) (tails_old)))))) len) ” &&
  “ (((@Zlength Int) ((((@sublist Int) ((0 : Int)) (left) (tails_old)) ++ (x :: ((@sublist Int) ((left + 1)) (numsSize) (tails_old)))))) = numsSize) ”
  &&  emp
)

noncomputable def lengthOfLNDS_entail_wit_8_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) (tails_old : (List Int)) (i : Int) (len : Int) (x : Int) (left : Int) (right : Int) ,
forall (PreH1 : (left ≠ len)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (((@Zlength Int) (tails_old)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l (0 : Int)))) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left <= len)) (PreH13 : (right = left)) (PreH14 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_old)) len)) (PreH15 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_old)) len)) (PreH16 : (LNDSOptimalLength l i len)) (PreH17 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_old)) len)) (PreH18 : (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_old)) len x left left)) ,
  (LNDTailsMinimality l (i + 1) ((@sublist Int) ((0 : Int)) (len) ((((@sublist Int) ((0 : Int)) (left) (tails_old)) ++ (x :: ((@sublist Int) ((left + 1)) (numsSize) (tails_old)))))) len)

noncomputable def lengthOfLNDS_entail_wit_8_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) (tails_old : (List Int)) (i : Int) (len : Int) (x : Int) (left : Int) (right : Int) ,
forall (PreH1 : (left ≠ len)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (((@Zlength Int) (tails_old)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l (0 : Int)))) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left <= len)) (PreH13 : (right = left)) (PreH14 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_old)) len)) (PreH15 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_old)) len)) (PreH16 : (LNDSOptimalLength l i len)) (PreH17 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_old)) len)) (PreH18 : (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_old)) len x left left)) ,
  (LNDSOptimalLength l (i + 1) len)

noncomputable def lengthOfLNDS_entail_wit_8_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) (tails_old : (List Int)) (i : Int) (len : Int) (x : Int) (left : Int) (right : Int) ,
forall (PreH1 : (left ≠ len)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (((@Zlength Int) (tails_old)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l (0 : Int)))) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left <= len)) (PreH13 : (right = left)) (PreH14 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_old)) len)) (PreH15 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_old)) len)) (PreH16 : (LNDSOptimalLength l i len)) (PreH17 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_old)) len)) (PreH18 : (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_old)) len x left left)) ,
  (LNDTailsRealizability l (i + 1) ((@sublist Int) ((0 : Int)) (len) ((((@sublist Int) ((0 : Int)) (left) (tails_old)) ++ (x :: ((@sublist Int) ((left + 1)) (numsSize) (tails_old)))))) len)

noncomputable def lengthOfLNDS_entail_wit_8_2_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) (tails_old : (List Int)) (i : Int) (len : Int) (x : Int) (left : Int) (right : Int) ,
forall (PreH1 : (left ≠ len)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (((@Zlength Int) (tails_old)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l (0 : Int)))) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left <= len)) (PreH13 : (right = left)) (PreH14 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_old)) len)) (PreH15 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_old)) len)) (PreH16 : (LNDSOptimalLength l i len)) (PreH17 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_old)) len)) (PreH18 : (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_old)) len x left left)) ,
  (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) ((((@sublist Int) ((0 : Int)) (left) (tails_old)) ++ (x :: ((@sublist Int) ((left + 1)) (numsSize) (tails_old)))))) len)

noncomputable def lengthOfLNDS_entail_wit_8_2_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) (tails_old : (List Int)) (i : Int) (len : Int) (x : Int) (left : Int) (right : Int) ,
forall (PreH1 : (left ≠ len)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (((@Zlength Int) (tails_old)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l (0 : Int)))) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left <= len)) (PreH13 : (right = left)) (PreH14 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_old)) len)) (PreH15 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_old)) len)) (PreH16 : (LNDSOptimalLength l i len)) (PreH17 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_old)) len)) (PreH18 : (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_old)) len x left left)) ,
  (((@Zlength Int) ((((@sublist Int) ((0 : Int)) (left) (tails_old)) ++ (x :: ((@sublist Int) ((left + 1)) (numsSize) (tails_old)))))) = numsSize)

noncomputable def lengthOfLNDS_entail_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (tails_cur : (List Int)) (i : Int) (len : Int) (x : Int) (left : Int) (right : Int) ,
forall (PreH1 : ((0 : Int) <= numsSize)) (PreH2 : (numsSize <= 100000)) (PreH3 : (((@Zlength Int) (l)) = numsSize)) (PreH4 : (((@Zlength Int) (tails_cur)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((0 : Int) <= len)) (PreH8 : (len <= (i + 1))) (PreH9 : (x = (Znth i l (0 : Int)))) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= len)) (PreH12 : (right = left)) (PreH13 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH14 : (LNDTailsRealizability l (i + 1) ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH15 : (LNDSOptimalLength l (i + 1) len)) (PreH16 : (LNDTailsMinimality l (i + 1) ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) ,
  (intArray.full nums numsSize l)
  ** (intArray.full ( &( "tails" ) ) numsSize tails_cur)
  ** (intArray.undef_seg ( &( "tails" ) ) numsSize 100000)
|--
  EX tails_cur_2 : (List Int),
  “ ((0 : Int) <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ (((@Zlength Int) (tails_cur_2)) = numsSize) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= numsSize) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= (i + 1)) ” &&
  “ (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_cur_2)) len) ” &&
  “ (LNDTailsRealizability l (i + 1) ((@sublist Int) ((0 : Int)) (len) (tails_cur_2)) len) ” &&
  “ (LNDSOptimalLength l (i + 1) len) ” &&
  “ (LNDTailsMinimality l (i + 1) ((@sublist Int) ((0 : Int)) (len) (tails_cur_2)) len) ”
  &&  (intArray.full nums numsSize l)
  ** (intArray.full ( &( "tails" ) ) numsSize tails_cur_2)
  ** (intArray.undef_seg ( &( "tails" ) ) numsSize 100000)

noncomputable def lengthOfLNDS_entail_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (nums : Int) (numsSize : Int) (tails_cur : (List Int)) (i : Int) (len : Int) ,
forall (PreH1 : (i >= numsSize)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (((@Zlength Int) (tails_cur)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= numsSize)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= i)) (PreH10 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH11 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH12 : (LNDSOptimalLength l i len)) (PreH13 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) ,
  (intArray.full nums numsSize l)
  ** (intArray.full ( &( "tails" ) ) numsSize tails_cur)
  ** (intArray.undef_seg ( &( "tails" ) ) numsSize 100000)
|--
  “ (LNDSLength l len) ”
  &&  (intArray.full nums numsSize l)
  ** (intArray.undef_full ( &( "tails" ) ) 100000)
) ∨
(
forall (l : (List Int)) (numsSize : Int) (tails_cur : (List Int)) (i : Int) (len : Int) ,
forall (PreH1 : (i >= numsSize)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (((@Zlength Int) (tails_cur)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= numsSize)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= i)) (PreH10 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH11 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH12 : (LNDSOptimalLength l i len)) (PreH13 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) ,
  (intArray.full ( &( "tails" ) ) numsSize tails_cur)
  ** (intArray.undef_seg ( &( "tails" ) ) numsSize 100000)
|--
  “ (LNDSLength l len) ”
  &&  (intArray.undef_full ( &( "tails" ) ) 100000)
)

noncomputable def lengthOfLNDS_entail_wit_10_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) (tails_cur : (List Int)) (i : Int) (len : Int) ,
forall (PreH1 : (i >= numsSize)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (((@Zlength Int) (tails_cur)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= numsSize)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= i)) (PreH10 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH11 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH12 : (LNDSOptimalLength l i len)) (PreH13 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) ,
  (intArray.full ( &( "tails" ) ) numsSize tails_cur)
  ** (intArray.undef_seg ( &( "tails" ) ) numsSize 100000)
|--
  “ (LNDSLength l len) ”

noncomputable def lengthOfLNDS_entail_wit_10_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) (tails_cur : (List Int)) (i : Int) (len : Int) ,
forall (PreH1 : (i >= numsSize)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (((@Zlength Int) (tails_cur)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= numsSize)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= i)) (PreH10 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH11 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH12 : (LNDSOptimalLength l i len)) (PreH13 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) ,
  (intArray.full ( &( "tails" ) ) numsSize tails_cur)
  ** (intArray.undef_seg ( &( "tails" ) ) numsSize 100000)
|--
  (intArray.undef_full ( &( "tails" ) ) 100000)

noncomputable def lengthOfLNDS_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (len : Int) ,
forall (PreH1 : (LNDSLength l len)) ,
  (intArray.full nums numsSize l)
|--
  “ (LNDSLength l len) ”
  &&  (intArray.full nums numsSize l)

noncomputable def lengthOfLNDS_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (initialized : (List Int)) (fill : Int) ,
forall (PreH1 : (fill < numsSize)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : ((0 : Int) <= fill)) (PreH6 : (fill <= numsSize)) (PreH7 : (((@Zlength Int) (initialized)) = fill)) ,
  (intArray.full nums numsSize l)
  ** (intArray.seg ( &( "tails" ) ) (0 : Int) fill initialized)
  ** (intArray.undef_seg ( &( "tails" ) ) fill 100000)
|--
  “ (fill < numsSize) ” &&
  “ ((0 : Int) <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ ((0 : Int) <= fill) ” &&
  “ (fill <= numsSize) ” &&
  “ (((@Zlength Int) (initialized)) = fill) ”
  &&  (((( &( "tails" ) ) + (fill * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ( &( "tails" ) ) (fill + 1) 100000)
  ** (intArray.full nums numsSize l)
  ** (intArray.seg ( &( "tails" ) ) (0 : Int) fill initialized)

noncomputable def lengthOfLNDS_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (tails_cur : (List Int)) (i : Int) (len : Int) ,
forall (PreH1 : (i < numsSize)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (((@Zlength Int) (tails_cur)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= numsSize)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= i)) (PreH10 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH11 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH12 : (LNDSOptimalLength l i len)) (PreH13 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) ,
  (intArray.full nums numsSize l)
  ** (intArray.full ( &( "tails" ) ) numsSize tails_cur)
  ** (intArray.undef_seg ( &( "tails" ) ) numsSize 100000)
|--
  “ (i < numsSize) ” &&
  “ ((0 : Int) <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ (((@Zlength Int) (tails_cur)) = numsSize) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= numsSize) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= i) ” &&
  “ (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len) ” &&
  “ (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len) ” &&
  “ (LNDSOptimalLength l i len) ” &&
  “ (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len) ”
  &&  (((nums + (i * sizeof(INT)))) # Int |-> ((Znth i l (0 : Int))))
  ** (intArray.missing_i nums i (0 : Int) numsSize l)
  ** (intArray.full ( &( "tails" ) ) numsSize tails_cur)
  ** (intArray.undef_seg ( &( "tails" ) ) numsSize 100000)

noncomputable def lengthOfLNDS_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (tails_cur : (List Int)) (i : Int) (len : Int) (x : Int) (left : Int) (right : Int) (mid : Int) ,
forall (PreH1 : ((0 : Int) <= numsSize)) (PreH2 : (numsSize <= 100000)) (PreH3 : (((@Zlength Int) (l)) = numsSize)) (PreH4 : (((@Zlength Int) (tails_cur)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((0 : Int) <= len)) (PreH8 : (len <= i)) (PreH9 : (x = (Znth i l (0 : Int)))) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left < right)) (PreH12 : (right <= len)) (PreH13 : (left <= mid)) (PreH14 : (mid < right)) (PreH15 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH16 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH17 : (LNDSOptimalLength l i len)) (PreH18 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH19 : (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len x left right)) ,
  (intArray.full nums numsSize l)
  ** (intArray.full ( &( "tails" ) ) numsSize tails_cur)
  ** (intArray.undef_seg ( &( "tails" ) ) numsSize 100000)
|--
  “ ((0 : Int) <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ (((@Zlength Int) (tails_cur)) = numsSize) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= i) ” &&
  “ (x = (Znth i l (0 : Int))) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < right) ” &&
  “ (right <= len) ” &&
  “ (left <= mid) ” &&
  “ (mid < right) ” &&
  “ (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len) ” &&
  “ (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len) ” &&
  “ (LNDSOptimalLength l i len) ” &&
  “ (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len) ” &&
  “ (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len x left right) ”
  &&  (((( &( "tails" ) ) + (mid * sizeof(INT)))) # Int |-> ((Znth mid tails_cur (0 : Int))))
  ** (intArray.missing_i ( &( "tails" ) ) mid (0 : Int) numsSize tails_cur)
  ** (intArray.full nums numsSize l)
  ** (intArray.undef_seg ( &( "tails" ) ) numsSize 100000)

noncomputable def lengthOfLNDS_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (tails_cur : (List Int)) (i : Int) (len : Int) (x : Int) (left : Int) (right : Int) ,
forall (PreH1 : (left >= right)) (PreH2 : ((0 : Int) <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : (((@Zlength Int) (tails_cur)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= len)) (PreH9 : (len <= i)) (PreH10 : (x = (Znth i l (0 : Int)))) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left <= right)) (PreH13 : (right <= len)) (PreH14 : (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH15 : (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH16 : (LNDSOptimalLength l i len)) (PreH17 : (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len)) (PreH18 : (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len x left right)) ,
  (intArray.full nums numsSize l)
  ** (intArray.full ( &( "tails" ) ) numsSize tails_cur)
  ** (intArray.undef_seg ( &( "tails" ) ) numsSize 100000)
|--
  “ (left >= right) ” &&
  “ ((0 : Int) <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ (((@Zlength Int) (tails_cur)) = numsSize) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((0 : Int) <= len) ” &&
  “ (len <= i) ” &&
  “ (x = (Znth i l (0 : Int))) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= right) ” &&
  “ (right <= len) ” &&
  “ (LNDTailsRepresentation ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len) ” &&
  “ (LNDTailsRealizability l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len) ” &&
  “ (LNDSOptimalLength l i len) ” &&
  “ (LNDTailsMinimality l i ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len) ” &&
  “ (UpperBoundPartition ((@sublist Int) ((0 : Int)) (len) (tails_cur)) len x left right) ”
  &&  (((( &( "tails" ) ) + (left * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "tails" ) ) left (0 : Int) numsSize tails_cur)
  ** (intArray.full nums numsSize l)
  ** (intArray.undef_seg ( &( "tails" ) ) numsSize 100000)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_lengthOfLNDS_safety_wit_1 : lengthOfLNDS_safety_wit_1 (programVariables := programVariables)
  proof_of_lengthOfLNDS_safety_wit_2 : lengthOfLNDS_safety_wit_2 (programVariables := programVariables)
  proof_of_lengthOfLNDS_safety_wit_3 : lengthOfLNDS_safety_wit_3 (programVariables := programVariables)
  proof_of_lengthOfLNDS_safety_wit_4 : lengthOfLNDS_safety_wit_4 (programVariables := programVariables)
  proof_of_lengthOfLNDS_safety_wit_5 : lengthOfLNDS_safety_wit_5 (programVariables := programVariables)
  proof_of_lengthOfLNDS_safety_wit_6 : lengthOfLNDS_safety_wit_6 (programVariables := programVariables)
  proof_of_lengthOfLNDS_safety_wit_7 : lengthOfLNDS_safety_wit_7 (programVariables := programVariables)
  proof_of_lengthOfLNDS_safety_wit_9 : lengthOfLNDS_safety_wit_9 (programVariables := programVariables)
  proof_of_lengthOfLNDS_safety_wit_10 : lengthOfLNDS_safety_wit_10 (programVariables := programVariables)
  proof_of_lengthOfLNDS_safety_wit_11 : lengthOfLNDS_safety_wit_11 (programVariables := programVariables)
  proof_of_lengthOfLNDS_safety_wit_12 : lengthOfLNDS_safety_wit_12 (programVariables := programVariables)
  proof_of_lengthOfLNDS_safety_wit_13 : lengthOfLNDS_safety_wit_13 (programVariables := programVariables)
  proof_of_lengthOfLNDS_safety_wit_14 : lengthOfLNDS_safety_wit_14 (programVariables := programVariables)
  proof_of_lengthOfLNDS_safety_wit_15 : lengthOfLNDS_safety_wit_15 (programVariables := programVariables)
  proof_of_lengthOfLNDS_safety_wit_16 : lengthOfLNDS_safety_wit_16 (programVariables := programVariables)
  proof_of_lengthOfLNDS_safety_wit_17 : lengthOfLNDS_safety_wit_17 (programVariables := programVariables)
  proof_of_lengthOfLNDS_entail_wit_9 : lengthOfLNDS_entail_wit_9 (programVariables := programVariables)
  proof_of_lengthOfLNDS_return_wit_1 : lengthOfLNDS_return_wit_1 (programVariables := programVariables)
  proof_of_lengthOfLNDS_partial_solve_wit_1 : lengthOfLNDS_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_lengthOfLNDS_partial_solve_wit_2 : lengthOfLNDS_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_lengthOfLNDS_partial_solve_wit_3 : lengthOfLNDS_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_lengthOfLNDS_partial_solve_wit_4 : lengthOfLNDS_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_lengthOfLNDS_safety_wit_8 : lengthOfLNDS_safety_wit_8 (programVariables := programVariables)
  proof_of_lengthOfLNDS_entail_wit_1 : lengthOfLNDS_entail_wit_1 (programVariables := programVariables)
  proof_of_lengthOfLNDS_entail_wit_2 : lengthOfLNDS_entail_wit_2 (programVariables := programVariables)
  proof_of_lengthOfLNDS_entail_wit_3 : lengthOfLNDS_entail_wit_3 (programVariables := programVariables)
  proof_of_lengthOfLNDS_entail_wit_4 : lengthOfLNDS_entail_wit_4 (programVariables := programVariables)
  proof_of_lengthOfLNDS_entail_wit_5 : lengthOfLNDS_entail_wit_5 (programVariables := programVariables)
  proof_of_lengthOfLNDS_entail_wit_6_1 : lengthOfLNDS_entail_wit_6_1 (programVariables := programVariables)
  proof_of_lengthOfLNDS_entail_wit_6_2 : lengthOfLNDS_entail_wit_6_2 (programVariables := programVariables)
  proof_of_lengthOfLNDS_entail_wit_7 : lengthOfLNDS_entail_wit_7 (programVariables := programVariables)
  proof_of_lengthOfLNDS_entail_wit_8_1 : lengthOfLNDS_entail_wit_8_1 (programVariables := programVariables)
  proof_of_lengthOfLNDS_entail_wit_8_2 : lengthOfLNDS_entail_wit_8_2 (programVariables := programVariables)
  proof_of_lengthOfLNDS_entail_wit_10 : lengthOfLNDS_entail_wit_10 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_goal
