import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib
import SimpleC.EE.LLM_bench.Codeforces.array2_ext_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes
open SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib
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

noncomputable def write_left_safety_wit_1 : Prop :=
  forall (before : (List Int)) (dst : Int) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  ((( &( "dst" ) )) # Ptr |-> (dst))
  ** (charArray.full dst 8 before)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def write_left_safety_wit_2 : Prop :=
  forall (before : (List Int)) (dst : Int) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  ((( &( "dst" ) )) # Ptr |-> (dst))
  ** (charArray.full dst 8 before)
|--
  “ (76 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 76) ”

noncomputable def write_left_safety_wit_3 : Prop :=
  forall (before : (List Int)) (dst : Int) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  (charArray.full dst 8 ((@replace_Znth Int) ((0 : Int)) (76) (before)))
  ** ((( &( "dst" ) )) # Ptr |-> (dst))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def write_left_safety_wit_4 : Prop :=
  forall (before : (List Int)) (dst : Int) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  (charArray.full dst 8 ((@replace_Znth Int) ((0 : Int)) (76) (before)))
  ** ((( &( "dst" ) )) # Ptr |-> (dst))
|--
  “ (69 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 69) ”

noncomputable def write_left_safety_wit_5 : Prop :=
  forall (before : (List Int)) (dst : Int) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  (charArray.full dst 8 ((@replace_Znth Int) (1) (69) (((@replace_Znth Int) ((0 : Int)) (76) (before)))))
  ** ((( &( "dst" ) )) # Ptr |-> (dst))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def write_left_safety_wit_6 : Prop :=
  forall (before : (List Int)) (dst : Int) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  (charArray.full dst 8 ((@replace_Znth Int) (1) (69) (((@replace_Znth Int) ((0 : Int)) (76) (before)))))
  ** ((( &( "dst" ) )) # Ptr |-> (dst))
|--
  “ (70 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 70) ”

noncomputable def write_left_safety_wit_7 : Prop :=
  forall (before : (List Int)) (dst : Int) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  (charArray.full dst 8 ((@replace_Znth Int) (2) (70) (((@replace_Znth Int) (1) (69) (((@replace_Znth Int) ((0 : Int)) (76) (before)))))))
  ** ((( &( "dst" ) )) # Ptr |-> (dst))
|--
  “ (3 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 3) ”

noncomputable def write_left_safety_wit_8 : Prop :=
  forall (before : (List Int)) (dst : Int) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  (charArray.full dst 8 ((@replace_Znth Int) (2) (70) (((@replace_Znth Int) (1) (69) (((@replace_Znth Int) ((0 : Int)) (76) (before)))))))
  ** ((( &( "dst" ) )) # Ptr |-> (dst))
|--
  “ (84 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 84) ”

noncomputable def write_left_safety_wit_9 : Prop :=
  forall (before : (List Int)) (dst : Int) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  (charArray.full dst 8 ((@replace_Znth Int) (3) (84) (((@replace_Znth Int) (2) (70) (((@replace_Znth Int) (1) (69) (((@replace_Znth Int) ((0 : Int)) (76) (before)))))))))
  ** ((( &( "dst" ) )) # Ptr |-> (dst))
|--
  “ (4 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 4) ”

noncomputable def write_left_safety_wit_10 : Prop :=
  forall (before : (List Int)) (dst : Int) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  (charArray.full dst 8 ((@replace_Znth Int) (3) (84) (((@replace_Znth Int) (2) (70) (((@replace_Znth Int) (1) (69) (((@replace_Znth Int) ((0 : Int)) (76) (before)))))))))
  ** ((( &( "dst" ) )) # Ptr |-> (dst))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def write_left_return_wit_1 : Prop :=
  (
forall (before : (List Int)) (dst : Int) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  (charArray.full dst 8 ((@replace_Znth Int) (4) ((0 : Int)) (((@replace_Znth Int) (3) (84) (((@replace_Znth Int) (2) (70) (((@replace_Znth Int) (1) (69) (((@replace_Znth Int) ((0 : Int)) (76) (before)))))))))))
|--
  EX after : (List Int),
  “ (((@Zlength Int) (after)) = 8) ” &&
  “ (ActionSlotBridge LeftAction before after) ”
  &&  (charArray.full dst 8 after)
) ∨
(
forall (before : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  TT && emp 
|--
  “ (ActionSlotBridge LeftAction before ((@replace_Znth Int) (4) ((0 : Int)) (((@replace_Znth Int) (3) (84) (((@replace_Znth Int) (2) (70) (((@replace_Znth Int) (1) (69) (((@replace_Znth Int) ((0 : Int)) (76) (before))))))))))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (4) ((0 : Int)) (((@replace_Znth Int) (3) (84) (((@replace_Znth Int) (2) (70) (((@replace_Znth Int) (1) (69) (((@replace_Znth Int) ((0 : Int)) (76) (before)))))))))))) = 8) ”
  &&  emp
)

noncomputable def write_left_return_wit_1_split_goal_1 : Prop :=
  forall (before : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  (ActionSlotBridge LeftAction before ((@replace_Znth Int) (4) ((0 : Int)) (((@replace_Znth Int) (3) (84) (((@replace_Znth Int) (2) (70) (((@replace_Znth Int) (1) (69) (((@replace_Znth Int) ((0 : Int)) (76) (before)))))))))))

noncomputable def write_left_return_wit_1_split_goal_2 : Prop :=
  forall (before : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  (((@Zlength Int) (((@replace_Znth Int) (4) ((0 : Int)) (((@replace_Znth Int) (3) (84) (((@replace_Znth Int) (2) (70) (((@replace_Znth Int) (1) (69) (((@replace_Znth Int) ((0 : Int)) (76) (before)))))))))))) = 8)

noncomputable def write_left_partial_solve_wit_1 : Prop :=
  forall (before : (List Int)) (dst : Int) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  (charArray.full dst 8 before)
|--
  “ (((@Zlength Int) (before)) = 8) ”
  &&  (((dst + ((0 : Int) * sizeof(CHAR)))) # Char |->_)
  ** (charArray.missing_i dst (0 : Int) (0 : Int) 8 before)

noncomputable def write_left_partial_solve_wit_2 : Prop :=
  forall (before : (List Int)) (dst : Int) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  (charArray.full dst 8 ((@replace_Znth Int) ((0 : Int)) (76) (before)))
|--
  “ (((@Zlength Int) (before)) = 8) ”
  &&  (((dst + (1 * sizeof(CHAR)))) # Char |->_)
  ** (charArray.missing_i dst 1 (0 : Int) 8 ((@replace_Znth Int) ((0 : Int)) (76) (before)))

noncomputable def write_left_partial_solve_wit_3 : Prop :=
  forall (before : (List Int)) (dst : Int) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  (charArray.full dst 8 ((@replace_Znth Int) (1) (69) (((@replace_Znth Int) ((0 : Int)) (76) (before)))))
|--
  “ (((@Zlength Int) (before)) = 8) ”
  &&  (((dst + (2 * sizeof(CHAR)))) # Char |->_)
  ** (charArray.missing_i dst 2 (0 : Int) 8 ((@replace_Znth Int) (1) (69) (((@replace_Znth Int) ((0 : Int)) (76) (before)))))

noncomputable def write_left_partial_solve_wit_4 : Prop :=
  forall (before : (List Int)) (dst : Int) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  (charArray.full dst 8 ((@replace_Znth Int) (2) (70) (((@replace_Znth Int) (1) (69) (((@replace_Znth Int) ((0 : Int)) (76) (before)))))))
|--
  “ (((@Zlength Int) (before)) = 8) ”
  &&  (((dst + (3 * sizeof(CHAR)))) # Char |->_)
  ** (charArray.missing_i dst 3 (0 : Int) 8 ((@replace_Znth Int) (2) (70) (((@replace_Znth Int) (1) (69) (((@replace_Znth Int) ((0 : Int)) (76) (before)))))))

noncomputable def write_left_partial_solve_wit_5 : Prop :=
  forall (before : (List Int)) (dst : Int) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  (charArray.full dst 8 ((@replace_Znth Int) (3) (84) (((@replace_Znth Int) (2) (70) (((@replace_Znth Int) (1) (69) (((@replace_Znth Int) ((0 : Int)) (76) (before)))))))))
|--
  “ (((@Zlength Int) (before)) = 8) ”
  &&  (((dst + (4 * sizeof(CHAR)))) # Char |->_)
  ** (charArray.missing_i dst 4 (0 : Int) 8 ((@replace_Znth Int) (3) (84) (((@replace_Znth Int) (2) (70) (((@replace_Znth Int) (1) (69) (((@replace_Znth Int) ((0 : Int)) (76) (before)))))))))

noncomputable def write_right_safety_wit_1 : Prop :=
  forall (before : (List Int)) (dst : Int) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  ((( &( "dst" ) )) # Ptr |-> (dst))
  ** (charArray.full dst 8 before)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def write_right_safety_wit_2 : Prop :=
  forall (before : (List Int)) (dst : Int) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  ((( &( "dst" ) )) # Ptr |-> (dst))
  ** (charArray.full dst 8 before)
|--
  “ (82 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 82) ”

noncomputable def write_right_safety_wit_3 : Prop :=
  forall (before : (List Int)) (dst : Int) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  (charArray.full dst 8 ((@replace_Znth Int) ((0 : Int)) (82) (before)))
  ** ((( &( "dst" ) )) # Ptr |-> (dst))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def write_right_safety_wit_4 : Prop :=
  forall (before : (List Int)) (dst : Int) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  (charArray.full dst 8 ((@replace_Znth Int) ((0 : Int)) (82) (before)))
  ** ((( &( "dst" ) )) # Ptr |-> (dst))
|--
  “ (73 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 73) ”

noncomputable def write_right_safety_wit_5 : Prop :=
  forall (before : (List Int)) (dst : Int) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  (charArray.full dst 8 ((@replace_Znth Int) (1) (73) (((@replace_Znth Int) ((0 : Int)) (82) (before)))))
  ** ((( &( "dst" ) )) # Ptr |-> (dst))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def write_right_safety_wit_6 : Prop :=
  forall (before : (List Int)) (dst : Int) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  (charArray.full dst 8 ((@replace_Znth Int) (1) (73) (((@replace_Znth Int) ((0 : Int)) (82) (before)))))
  ** ((( &( "dst" ) )) # Ptr |-> (dst))
|--
  “ (71 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 71) ”

noncomputable def write_right_safety_wit_7 : Prop :=
  forall (before : (List Int)) (dst : Int) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  (charArray.full dst 8 ((@replace_Znth Int) (2) (71) (((@replace_Znth Int) (1) (73) (((@replace_Znth Int) ((0 : Int)) (82) (before)))))))
  ** ((( &( "dst" ) )) # Ptr |-> (dst))
|--
  “ (3 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 3) ”

noncomputable def write_right_safety_wit_8 : Prop :=
  forall (before : (List Int)) (dst : Int) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  (charArray.full dst 8 ((@replace_Znth Int) (2) (71) (((@replace_Znth Int) (1) (73) (((@replace_Znth Int) ((0 : Int)) (82) (before)))))))
  ** ((( &( "dst" ) )) # Ptr |-> (dst))
|--
  “ (72 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 72) ”

noncomputable def write_right_safety_wit_9 : Prop :=
  forall (before : (List Int)) (dst : Int) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  (charArray.full dst 8 ((@replace_Znth Int) (3) (72) (((@replace_Znth Int) (2) (71) (((@replace_Znth Int) (1) (73) (((@replace_Znth Int) ((0 : Int)) (82) (before)))))))))
  ** ((( &( "dst" ) )) # Ptr |-> (dst))
|--
  “ (4 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 4) ”

noncomputable def write_right_safety_wit_10 : Prop :=
  forall (before : (List Int)) (dst : Int) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  (charArray.full dst 8 ((@replace_Znth Int) (3) (72) (((@replace_Znth Int) (2) (71) (((@replace_Znth Int) (1) (73) (((@replace_Znth Int) ((0 : Int)) (82) (before)))))))))
  ** ((( &( "dst" ) )) # Ptr |-> (dst))
|--
  “ (84 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 84) ”

noncomputable def write_right_safety_wit_11 : Prop :=
  forall (before : (List Int)) (dst : Int) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  (charArray.full dst 8 ((@replace_Znth Int) (4) (84) (((@replace_Znth Int) (3) (72) (((@replace_Znth Int) (2) (71) (((@replace_Znth Int) (1) (73) (((@replace_Znth Int) ((0 : Int)) (82) (before)))))))))))
  ** ((( &( "dst" ) )) # Ptr |-> (dst))
|--
  “ (5 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 5) ”

noncomputable def write_right_safety_wit_12 : Prop :=
  forall (before : (List Int)) (dst : Int) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  (charArray.full dst 8 ((@replace_Znth Int) (4) (84) (((@replace_Znth Int) (3) (72) (((@replace_Znth Int) (2) (71) (((@replace_Znth Int) (1) (73) (((@replace_Znth Int) ((0 : Int)) (82) (before)))))))))))
  ** ((( &( "dst" ) )) # Ptr |-> (dst))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def write_right_return_wit_1 : Prop :=
  (
forall (before : (List Int)) (dst : Int) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  (charArray.full dst 8 ((@replace_Znth Int) (5) ((0 : Int)) (((@replace_Znth Int) (4) (84) (((@replace_Znth Int) (3) (72) (((@replace_Znth Int) (2) (71) (((@replace_Znth Int) (1) (73) (((@replace_Znth Int) ((0 : Int)) (82) (before)))))))))))))
|--
  EX after : (List Int),
  “ (((@Zlength Int) (after)) = 8) ” &&
  “ (ActionSlotBridge RightAction before after) ”
  &&  (charArray.full dst 8 after)
) ∨
(
forall (before : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  TT && emp 
|--
  “ (ActionSlotBridge RightAction before ((@replace_Znth Int) (5) ((0 : Int)) (((@replace_Znth Int) (4) (84) (((@replace_Znth Int) (3) (72) (((@replace_Znth Int) (2) (71) (((@replace_Znth Int) (1) (73) (((@replace_Znth Int) ((0 : Int)) (82) (before))))))))))))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (5) ((0 : Int)) (((@replace_Znth Int) (4) (84) (((@replace_Znth Int) (3) (72) (((@replace_Znth Int) (2) (71) (((@replace_Znth Int) (1) (73) (((@replace_Znth Int) ((0 : Int)) (82) (before)))))))))))))) = 8) ”
  &&  emp
)

noncomputable def write_right_return_wit_1_split_goal_1 : Prop :=
  forall (before : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  (ActionSlotBridge RightAction before ((@replace_Znth Int) (5) ((0 : Int)) (((@replace_Znth Int) (4) (84) (((@replace_Znth Int) (3) (72) (((@replace_Znth Int) (2) (71) (((@replace_Znth Int) (1) (73) (((@replace_Znth Int) ((0 : Int)) (82) (before)))))))))))))

noncomputable def write_right_return_wit_1_split_goal_2 : Prop :=
  forall (before : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  (((@Zlength Int) (((@replace_Znth Int) (5) ((0 : Int)) (((@replace_Znth Int) (4) (84) (((@replace_Znth Int) (3) (72) (((@replace_Znth Int) (2) (71) (((@replace_Znth Int) (1) (73) (((@replace_Znth Int) ((0 : Int)) (82) (before)))))))))))))) = 8)

noncomputable def write_right_partial_solve_wit_1 : Prop :=
  forall (before : (List Int)) (dst : Int) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  (charArray.full dst 8 before)
|--
  “ (((@Zlength Int) (before)) = 8) ”
  &&  (((dst + ((0 : Int) * sizeof(CHAR)))) # Char |->_)
  ** (charArray.missing_i dst (0 : Int) (0 : Int) 8 before)

noncomputable def write_right_partial_solve_wit_2 : Prop :=
  forall (before : (List Int)) (dst : Int) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  (charArray.full dst 8 ((@replace_Znth Int) ((0 : Int)) (82) (before)))
|--
  “ (((@Zlength Int) (before)) = 8) ”
  &&  (((dst + (1 * sizeof(CHAR)))) # Char |->_)
  ** (charArray.missing_i dst 1 (0 : Int) 8 ((@replace_Znth Int) ((0 : Int)) (82) (before)))

noncomputable def write_right_partial_solve_wit_3 : Prop :=
  forall (before : (List Int)) (dst : Int) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  (charArray.full dst 8 ((@replace_Znth Int) (1) (73) (((@replace_Znth Int) ((0 : Int)) (82) (before)))))
|--
  “ (((@Zlength Int) (before)) = 8) ”
  &&  (((dst + (2 * sizeof(CHAR)))) # Char |->_)
  ** (charArray.missing_i dst 2 (0 : Int) 8 ((@replace_Znth Int) (1) (73) (((@replace_Znth Int) ((0 : Int)) (82) (before)))))

noncomputable def write_right_partial_solve_wit_4 : Prop :=
  forall (before : (List Int)) (dst : Int) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  (charArray.full dst 8 ((@replace_Znth Int) (2) (71) (((@replace_Znth Int) (1) (73) (((@replace_Znth Int) ((0 : Int)) (82) (before)))))))
|--
  “ (((@Zlength Int) (before)) = 8) ”
  &&  (((dst + (3 * sizeof(CHAR)))) # Char |->_)
  ** (charArray.missing_i dst 3 (0 : Int) 8 ((@replace_Znth Int) (2) (71) (((@replace_Znth Int) (1) (73) (((@replace_Znth Int) ((0 : Int)) (82) (before)))))))

noncomputable def write_right_partial_solve_wit_5 : Prop :=
  forall (before : (List Int)) (dst : Int) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  (charArray.full dst 8 ((@replace_Znth Int) (3) (72) (((@replace_Znth Int) (2) (71) (((@replace_Znth Int) (1) (73) (((@replace_Znth Int) ((0 : Int)) (82) (before)))))))))
|--
  “ (((@Zlength Int) (before)) = 8) ”
  &&  (((dst + (4 * sizeof(CHAR)))) # Char |->_)
  ** (charArray.missing_i dst 4 (0 : Int) 8 ((@replace_Znth Int) (3) (72) (((@replace_Znth Int) (2) (71) (((@replace_Znth Int) (1) (73) (((@replace_Znth Int) ((0 : Int)) (82) (before)))))))))

noncomputable def write_right_partial_solve_wit_6 : Prop :=
  forall (before : (List Int)) (dst : Int) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  (charArray.full dst 8 ((@replace_Znth Int) (4) (84) (((@replace_Znth Int) (3) (72) (((@replace_Znth Int) (2) (71) (((@replace_Znth Int) (1) (73) (((@replace_Znth Int) ((0 : Int)) (82) (before)))))))))))
|--
  “ (((@Zlength Int) (before)) = 8) ”
  &&  (((dst + (5 * sizeof(CHAR)))) # Char |->_)
  ** (charArray.missing_i dst 5 (0 : Int) 8 ((@replace_Znth Int) (4) (84) (((@replace_Znth Int) (3) (72) (((@replace_Znth Int) (2) (71) (((@replace_Znth Int) (1) (73) (((@replace_Znth Int) ((0 : Int)) (82) (before)))))))))))

noncomputable def write_print_safety_wit_1 : Prop :=
  forall (before : (List Int)) (dst : Int) (ch : Int) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  ((( &( "dst" ) )) # Ptr |-> (dst))
  ** ((( &( "ch" ) )) # Char |-> (ch))
  ** (charArray.full dst 8 before)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def write_print_safety_wit_2 : Prop :=
  forall (before : (List Int)) (dst : Int) (ch : Int) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  ((( &( "dst" ) )) # Ptr |-> (dst))
  ** ((( &( "ch" ) )) # Char |-> (ch))
  ** (charArray.full dst 8 before)
|--
  “ (80 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 80) ”

noncomputable def write_print_safety_wit_3 : Prop :=
  forall (before : (List Int)) (dst : Int) (ch : Int) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  (charArray.full dst 8 ((@replace_Znth Int) ((0 : Int)) (80) (before)))
  ** ((( &( "dst" ) )) # Ptr |-> (dst))
  ** ((( &( "ch" ) )) # Char |-> (ch))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def write_print_safety_wit_4 : Prop :=
  forall (before : (List Int)) (dst : Int) (ch : Int) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  (charArray.full dst 8 ((@replace_Znth Int) ((0 : Int)) (80) (before)))
  ** ((( &( "dst" ) )) # Ptr |-> (dst))
  ** ((( &( "ch" ) )) # Char |-> (ch))
|--
  “ (82 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 82) ”

noncomputable def write_print_safety_wit_5 : Prop :=
  forall (before : (List Int)) (dst : Int) (ch : Int) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  (charArray.full dst 8 ((@replace_Znth Int) (1) (82) (((@replace_Znth Int) ((0 : Int)) (80) (before)))))
  ** ((( &( "dst" ) )) # Ptr |-> (dst))
  ** ((( &( "ch" ) )) # Char |-> (ch))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def write_print_safety_wit_6 : Prop :=
  forall (before : (List Int)) (dst : Int) (ch : Int) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  (charArray.full dst 8 ((@replace_Znth Int) (1) (82) (((@replace_Znth Int) ((0 : Int)) (80) (before)))))
  ** ((( &( "dst" ) )) # Ptr |-> (dst))
  ** ((( &( "ch" ) )) # Char |-> (ch))
|--
  “ (73 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 73) ”

noncomputable def write_print_safety_wit_7 : Prop :=
  forall (before : (List Int)) (dst : Int) (ch : Int) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  (charArray.full dst 8 ((@replace_Znth Int) (2) (73) (((@replace_Znth Int) (1) (82) (((@replace_Znth Int) ((0 : Int)) (80) (before)))))))
  ** ((( &( "dst" ) )) # Ptr |-> (dst))
  ** ((( &( "ch" ) )) # Char |-> (ch))
|--
  “ (3 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 3) ”

noncomputable def write_print_safety_wit_8 : Prop :=
  forall (before : (List Int)) (dst : Int) (ch : Int) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  (charArray.full dst 8 ((@replace_Znth Int) (2) (73) (((@replace_Znth Int) (1) (82) (((@replace_Znth Int) ((0 : Int)) (80) (before)))))))
  ** ((( &( "dst" ) )) # Ptr |-> (dst))
  ** ((( &( "ch" ) )) # Char |-> (ch))
|--
  “ (78 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 78) ”

noncomputable def write_print_safety_wit_9 : Prop :=
  forall (before : (List Int)) (dst : Int) (ch : Int) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  (charArray.full dst 8 ((@replace_Znth Int) (3) (78) (((@replace_Znth Int) (2) (73) (((@replace_Znth Int) (1) (82) (((@replace_Znth Int) ((0 : Int)) (80) (before)))))))))
  ** ((( &( "dst" ) )) # Ptr |-> (dst))
  ** ((( &( "ch" ) )) # Char |-> (ch))
|--
  “ (4 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 4) ”

noncomputable def write_print_safety_wit_10 : Prop :=
  forall (before : (List Int)) (dst : Int) (ch : Int) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  (charArray.full dst 8 ((@replace_Znth Int) (3) (78) (((@replace_Znth Int) (2) (73) (((@replace_Znth Int) (1) (82) (((@replace_Znth Int) ((0 : Int)) (80) (before)))))))))
  ** ((( &( "dst" ) )) # Ptr |-> (dst))
  ** ((( &( "ch" ) )) # Char |-> (ch))
|--
  “ (84 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 84) ”

noncomputable def write_print_safety_wit_11 : Prop :=
  forall (before : (List Int)) (dst : Int) (ch : Int) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  (charArray.full dst 8 ((@replace_Znth Int) (4) (84) (((@replace_Znth Int) (3) (78) (((@replace_Znth Int) (2) (73) (((@replace_Znth Int) (1) (82) (((@replace_Znth Int) ((0 : Int)) (80) (before)))))))))))
  ** ((( &( "dst" ) )) # Ptr |-> (dst))
  ** ((( &( "ch" ) )) # Char |-> (ch))
|--
  “ (5 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 5) ”

noncomputable def write_print_safety_wit_12 : Prop :=
  forall (before : (List Int)) (dst : Int) (ch : Int) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  (charArray.full dst 8 ((@replace_Znth Int) (4) (84) (((@replace_Znth Int) (3) (78) (((@replace_Znth Int) (2) (73) (((@replace_Znth Int) (1) (82) (((@replace_Znth Int) ((0 : Int)) (80) (before)))))))))))
  ** ((( &( "dst" ) )) # Ptr |-> (dst))
  ** ((( &( "ch" ) )) # Char |-> (ch))
|--
  “ (32 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 32) ”

noncomputable def write_print_safety_wit_13 : Prop :=
  forall (before : (List Int)) (dst : Int) (ch : Int) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  (charArray.full dst 8 ((@replace_Znth Int) (5) (32) (((@replace_Znth Int) (4) (84) (((@replace_Znth Int) (3) (78) (((@replace_Znth Int) (2) (73) (((@replace_Znth Int) (1) (82) (((@replace_Znth Int) ((0 : Int)) (80) (before)))))))))))))
  ** ((( &( "dst" ) )) # Ptr |-> (dst))
  ** ((( &( "ch" ) )) # Char |-> (ch))
|--
  “ (6 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 6) ”

noncomputable def write_print_safety_wit_14 : Prop :=
  forall (before : (List Int)) (dst : Int) (ch : Int) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  (charArray.full dst 8 ((@replace_Znth Int) (6) (ch) (((@replace_Znth Int) (5) (32) (((@replace_Znth Int) (4) (84) (((@replace_Znth Int) (3) (78) (((@replace_Znth Int) (2) (73) (((@replace_Znth Int) (1) (82) (((@replace_Znth Int) ((0 : Int)) (80) (before)))))))))))))))
  ** ((( &( "dst" ) )) # Ptr |-> (dst))
  ** ((( &( "ch" ) )) # Char |-> (ch))
|--
  “ (7 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 7) ”

noncomputable def write_print_safety_wit_15 : Prop :=
  forall (before : (List Int)) (dst : Int) (ch : Int) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  (charArray.full dst 8 ((@replace_Znth Int) (6) (ch) (((@replace_Znth Int) (5) (32) (((@replace_Znth Int) (4) (84) (((@replace_Znth Int) (3) (78) (((@replace_Znth Int) (2) (73) (((@replace_Znth Int) (1) (82) (((@replace_Znth Int) ((0 : Int)) (80) (before)))))))))))))))
  ** ((( &( "dst" ) )) # Ptr |-> (dst))
  ** ((( &( "ch" ) )) # Char |-> (ch))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def write_print_return_wit_1 : Prop :=
  (
forall (before : (List Int)) (dst : Int) (ch : Int) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  (charArray.full dst 8 ((@replace_Znth Int) (7) ((0 : Int)) (((@replace_Znth Int) (6) (ch) (((@replace_Znth Int) (5) (32) (((@replace_Znth Int) (4) (84) (((@replace_Znth Int) (3) (78) (((@replace_Znth Int) (2) (73) (((@replace_Znth Int) (1) (82) (((@replace_Znth Int) ((0 : Int)) (80) (before)))))))))))))))))
|--
  EX after : (List Int),
  “ (((@Zlength Int) (after)) = 8) ” &&
  “ (ActionSlotBridge (PrintAction (ch)) before after) ”
  &&  (charArray.full dst 8 after)
) ∨
(
forall (before : (List Int)) (ch : Int) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  TT && emp 
|--
  “ (ActionSlotBridge (PrintAction (ch)) before ((@replace_Znth Int) (7) ((0 : Int)) (((@replace_Znth Int) (6) (ch) (((@replace_Znth Int) (5) (32) (((@replace_Znth Int) (4) (84) (((@replace_Znth Int) (3) (78) (((@replace_Znth Int) (2) (73) (((@replace_Znth Int) (1) (82) (((@replace_Znth Int) ((0 : Int)) (80) (before))))))))))))))))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (7) ((0 : Int)) (((@replace_Znth Int) (6) (ch) (((@replace_Znth Int) (5) (32) (((@replace_Znth Int) (4) (84) (((@replace_Znth Int) (3) (78) (((@replace_Znth Int) (2) (73) (((@replace_Znth Int) (1) (82) (((@replace_Znth Int) ((0 : Int)) (80) (before)))))))))))))))))) = 8) ”
  &&  emp
)

noncomputable def write_print_return_wit_1_split_goal_1 : Prop :=
  forall (before : (List Int)) (ch : Int) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  (ActionSlotBridge (PrintAction (ch)) before ((@replace_Znth Int) (7) ((0 : Int)) (((@replace_Znth Int) (6) (ch) (((@replace_Znth Int) (5) (32) (((@replace_Znth Int) (4) (84) (((@replace_Znth Int) (3) (78) (((@replace_Znth Int) (2) (73) (((@replace_Znth Int) (1) (82) (((@replace_Znth Int) ((0 : Int)) (80) (before)))))))))))))))))

noncomputable def write_print_return_wit_1_split_goal_2 : Prop :=
  forall (before : (List Int)) (ch : Int) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  (((@Zlength Int) (((@replace_Znth Int) (7) ((0 : Int)) (((@replace_Znth Int) (6) (ch) (((@replace_Znth Int) (5) (32) (((@replace_Znth Int) (4) (84) (((@replace_Znth Int) (3) (78) (((@replace_Znth Int) (2) (73) (((@replace_Znth Int) (1) (82) (((@replace_Znth Int) ((0 : Int)) (80) (before)))))))))))))))))) = 8)

noncomputable def write_print_partial_solve_wit_1 : Prop :=
  forall (before : (List Int)) (dst : Int) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  (charArray.full dst 8 before)
|--
  “ (((@Zlength Int) (before)) = 8) ”
  &&  (((dst + ((0 : Int) * sizeof(CHAR)))) # Char |->_)
  ** (charArray.missing_i dst (0 : Int) (0 : Int) 8 before)

noncomputable def write_print_partial_solve_wit_2 : Prop :=
  forall (before : (List Int)) (dst : Int) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  (charArray.full dst 8 ((@replace_Znth Int) ((0 : Int)) (80) (before)))
|--
  “ (((@Zlength Int) (before)) = 8) ”
  &&  (((dst + (1 * sizeof(CHAR)))) # Char |->_)
  ** (charArray.missing_i dst 1 (0 : Int) 8 ((@replace_Znth Int) ((0 : Int)) (80) (before)))

noncomputable def write_print_partial_solve_wit_3 : Prop :=
  forall (before : (List Int)) (dst : Int) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  (charArray.full dst 8 ((@replace_Znth Int) (1) (82) (((@replace_Znth Int) ((0 : Int)) (80) (before)))))
|--
  “ (((@Zlength Int) (before)) = 8) ”
  &&  (((dst + (2 * sizeof(CHAR)))) # Char |->_)
  ** (charArray.missing_i dst 2 (0 : Int) 8 ((@replace_Znth Int) (1) (82) (((@replace_Znth Int) ((0 : Int)) (80) (before)))))

noncomputable def write_print_partial_solve_wit_4 : Prop :=
  forall (before : (List Int)) (dst : Int) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  (charArray.full dst 8 ((@replace_Znth Int) (2) (73) (((@replace_Znth Int) (1) (82) (((@replace_Znth Int) ((0 : Int)) (80) (before)))))))
|--
  “ (((@Zlength Int) (before)) = 8) ”
  &&  (((dst + (3 * sizeof(CHAR)))) # Char |->_)
  ** (charArray.missing_i dst 3 (0 : Int) 8 ((@replace_Znth Int) (2) (73) (((@replace_Znth Int) (1) (82) (((@replace_Znth Int) ((0 : Int)) (80) (before)))))))

noncomputable def write_print_partial_solve_wit_5 : Prop :=
  forall (before : (List Int)) (dst : Int) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  (charArray.full dst 8 ((@replace_Znth Int) (3) (78) (((@replace_Znth Int) (2) (73) (((@replace_Znth Int) (1) (82) (((@replace_Znth Int) ((0 : Int)) (80) (before)))))))))
|--
  “ (((@Zlength Int) (before)) = 8) ”
  &&  (((dst + (4 * sizeof(CHAR)))) # Char |->_)
  ** (charArray.missing_i dst 4 (0 : Int) 8 ((@replace_Znth Int) (3) (78) (((@replace_Znth Int) (2) (73) (((@replace_Znth Int) (1) (82) (((@replace_Znth Int) ((0 : Int)) (80) (before)))))))))

noncomputable def write_print_partial_solve_wit_6 : Prop :=
  forall (before : (List Int)) (dst : Int) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  (charArray.full dst 8 ((@replace_Znth Int) (4) (84) (((@replace_Znth Int) (3) (78) (((@replace_Znth Int) (2) (73) (((@replace_Znth Int) (1) (82) (((@replace_Znth Int) ((0 : Int)) (80) (before)))))))))))
|--
  “ (((@Zlength Int) (before)) = 8) ”
  &&  (((dst + (5 * sizeof(CHAR)))) # Char |->_)
  ** (charArray.missing_i dst 5 (0 : Int) 8 ((@replace_Znth Int) (4) (84) (((@replace_Znth Int) (3) (78) (((@replace_Znth Int) (2) (73) (((@replace_Znth Int) (1) (82) (((@replace_Znth Int) ((0 : Int)) (80) (before)))))))))))

noncomputable def write_print_partial_solve_wit_7 : Prop :=
  forall (before : (List Int)) (dst : Int) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  (charArray.full dst 8 ((@replace_Znth Int) (5) (32) (((@replace_Znth Int) (4) (84) (((@replace_Znth Int) (3) (78) (((@replace_Znth Int) (2) (73) (((@replace_Znth Int) (1) (82) (((@replace_Znth Int) ((0 : Int)) (80) (before)))))))))))))
|--
  “ (((@Zlength Int) (before)) = 8) ”
  &&  (((dst + (6 * sizeof(CHAR)))) # Char |->_)
  ** (charArray.missing_i dst 6 (0 : Int) 8 ((@replace_Znth Int) (5) (32) (((@replace_Znth Int) (4) (84) (((@replace_Znth Int) (3) (78) (((@replace_Znth Int) (2) (73) (((@replace_Znth Int) (1) (82) (((@replace_Znth Int) ((0 : Int)) (80) (before)))))))))))))

noncomputable def write_print_partial_solve_wit_8 : Prop :=
  forall (before : (List Int)) (dst : Int) (ch : Int) ,
forall (PreH1 : (((@Zlength Int) (before)) = 8)) ,
  (charArray.full dst 8 ((@replace_Znth Int) (6) (ch) (((@replace_Znth Int) (5) (32) (((@replace_Znth Int) (4) (84) (((@replace_Znth Int) (3) (78) (((@replace_Znth Int) (2) (73) (((@replace_Znth Int) (1) (82) (((@replace_Znth Int) ((0 : Int)) (80) (before)))))))))))))))
|--
  “ (((@Zlength Int) (before)) = 8) ”
  &&  (((dst + (7 * sizeof(CHAR)))) # Char |->_)
  ** (charArray.missing_i dst 7 (0 : Int) 8 ((@replace_Znth Int) (6) (ch) (((@replace_Znth Int) (5) (32) (((@replace_Znth Int) (4) (84) (((@replace_Znth Int) (3) (78) (((@replace_Znth Int) (2) (73) (((@replace_Znth Int) (1) (82) (((@replace_Znth Int) ((0 : Int)) (80) (before)))))))))))))))

noncomputable def solver_safety_wit_1 : Prop :=
  forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((((((65 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 90)) ∨ ((48 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 57))) ∨ ((Znth i text (0 : Int)) = 46)) ∨ ((Znth i text (0 : Int)) = 33)) ∨ ((Znth i text (0 : Int)) = 44)) ∨ ((Znth i text (0 : Int)) = 63)))) (PreH6 : (n = ((@Zlength Int) (text)))) (PreH7 : (k = cursor)) (PreH8 : (((@Zlength (List Int)) (out_before)) = (3 * n))) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i out_before __default))) = 8))) ,
  ((( &( "t" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (charArray.full s n text)
  ** (charArray2.full out (3 * n) 8 out_before)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 : Prop :=
  forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((((((65 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 90)) ∨ ((48 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 57))) ∨ ((Znth i text (0 : Int)) = 46)) ∨ ((Znth i text (0 : Int)) = 33)) ∨ ((Znth i text (0 : Int)) = 44)) ∨ ((Znth i text (0 : Int)) = 63)))) (PreH6 : (n = ((@Zlength Int) (text)))) (PreH7 : (k = cursor)) (PreH8 : (((@Zlength (List Int)) (out_before)) = (3 * n))) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i out_before __default))) = 8))) ,
  ((( &( "t" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (charArray.full s n text)
  ** (charArray2.full out (3 * n) 8 out_before)
|--
  “ ((n - k) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - k)) ”

noncomputable def solver_safety_wit_3 : Prop :=
  forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((((((65 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 90)) ∨ ((48 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 57))) ∨ ((Znth i text (0 : Int)) = 46)) ∨ ((Znth i text (0 : Int)) = 33)) ∨ ((Znth i text (0 : Int)) = 44)) ∨ ((Znth i text (0 : Int)) = 63)))) (PreH6 : (n = ((@Zlength Int) (text)))) (PreH7 : (k = cursor)) (PreH8 : (((@Zlength (List Int)) (out_before)) = (3 * n))) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i out_before __default))) = 8))) ,
  ((( &( "t" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (charArray.full s n text)
  ** (charArray2.full out (3 * n) 8 out_before)
|--
  “ ((k - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k - 1)) ”

noncomputable def solver_safety_wit_4 : Prop :=
  forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((((((65 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 90)) ∨ ((48 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 57))) ∨ ((Znth i text (0 : Int)) = 46)) ∨ ((Znth i text (0 : Int)) = 33)) ∨ ((Znth i text (0 : Int)) = 44)) ∨ ((Znth i text (0 : Int)) = 63)))) (PreH6 : (n = ((@Zlength Int) (text)))) (PreH7 : (k = cursor)) (PreH8 : (((@Zlength (List Int)) (out_before)) = (3 * n))) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i out_before __default))) = 8))) ,
  ((( &( "t" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (charArray.full s n text)
  ** (charArray2.full out (3 * n) 8 out_before)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_5 : Prop :=
  forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH6 : (n = ((@Zlength Int) (text)))) (PreH7 : (k = cursor)) (PreH8 : ((k - 1) <= (n - k))) (PreH9 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text)))) (PreH10 : (1 <= p)) (PreH11 : (p <= k)) (PreH12 : ((0 : Int) <= t)) (PreH13 : (t < (3 * n))) (PreH14 : (((t + (p - 1)) + ((2 * n) - 1)) < (3 * n))) (PreH15 : (t = ((@Zlength (Int × Int)) ((LeftWalkPlan (k) (p)))))) (PreH16 : (SolverOutputBridge (3 * n) (LeftWalkPlan (k) (p)) t out_before rows)) (PreH17 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (charArray.full s n text)
  ** (charArray2.full out (3 * n) 8 rows)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_6 : Prop :=
  forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH6 : (n = ((@Zlength Int) (text)))) (PreH7 : (k = cursor)) (PreH8 : ((k - 1) <= (n - k))) (PreH9 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text)))) (PreH10 : (1 < p)) (PreH11 : (p <= k)) (PreH12 : ((0 : Int) <= t)) (PreH13 : (t < (3 * n))) (PreH14 : ((0 : Int) <= (t + 1))) (PreH15 : ((t + 1) < (3 * n))) (PreH16 : (((t + (p - 1)) + ((2 * n) - 1)) < (3 * n))) (PreH17 : (t = ((@Zlength (Int × Int)) ((LeftWalkPlan (k) (p)))))) (PreH18 : (SolverOutputBridge (3 * n) (LeftWalkPlan (k) (p)) t out_before rows)) (PreH19 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH20 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (charArray.full s n text)
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
  ** (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 (Znth t rows __default))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_7 : Prop :=
  forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) (after : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength Int) (after)) = 8)) (PreH2 : (ActionSlotBridge LeftAction (Znth t rows __default) after)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (k = cursor)) (PreH10 : ((k - 1) <= (n - k))) (PreH11 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text)))) (PreH12 : (1 < p)) (PreH13 : (p <= k)) (PreH14 : ((0 : Int) <= t)) (PreH15 : (t < (3 * n))) (PreH16 : ((0 : Int) <= (t + 1))) (PreH17 : ((t + 1) < (3 * n))) (PreH18 : (((t + (p - 1)) + ((2 * n) - 1)) < (3 * n))) (PreH19 : (t = ((@Zlength (Int × Int)) ((LeftWalkPlan (k) (p)))))) (PreH20 : (SolverOutputBridge (3 * n) (LeftWalkPlan (k) (p)) t out_before rows)) (PreH21 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH22 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 after)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (charArray.full s n text)
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
|--
  “ ((t + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (t + 1)) ”

noncomputable def solver_safety_wit_8 : Prop :=
  forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) (after : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength Int) (after)) = 8)) (PreH2 : (ActionSlotBridge LeftAction (Znth t rows __default) after)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (k = cursor)) (PreH10 : ((k - 1) <= (n - k))) (PreH11 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text)))) (PreH12 : (1 < p)) (PreH13 : (p <= k)) (PreH14 : ((0 : Int) <= t)) (PreH15 : (t < (3 * n))) (PreH16 : ((0 : Int) <= (t + 1))) (PreH17 : ((t + 1) < (3 * n))) (PreH18 : (((t + (p - 1)) + ((2 * n) - 1)) < (3 * n))) (PreH19 : (t = ((@Zlength (Int × Int)) ((LeftWalkPlan (k) (p)))))) (PreH20 : (SolverOutputBridge (3 * n) (LeftWalkPlan (k) (p)) t out_before rows)) (PreH21 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH22 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 after)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (charArray.full s n text)
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_9 : Prop :=
  forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) (after : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength Int) (after)) = 8)) (PreH2 : (ActionSlotBridge LeftAction (Znth t rows __default) after)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (k = cursor)) (PreH10 : ((k - 1) <= (n - k))) (PreH11 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text)))) (PreH12 : (1 < p)) (PreH13 : (p <= k)) (PreH14 : ((0 : Int) <= t)) (PreH15 : (t < (3 * n))) (PreH16 : ((0 : Int) <= (t + 1))) (PreH17 : ((t + 1) < (3 * n))) (PreH18 : (((t + (p - 1)) + ((2 * n) - 1)) < (3 * n))) (PreH19 : (t = ((@Zlength (Int × Int)) ((LeftWalkPlan (k) (p)))))) (PreH20 : (SolverOutputBridge (3 * n) (LeftWalkPlan (k) (p)) t out_before rows)) (PreH21 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH22 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 after)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "t" ) )) # Int |-> ((t + 1)))
  ** (charArray.full s n text)
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
|--
  “ ((p - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (p - 1)) ”

noncomputable def solver_safety_wit_10 : Prop :=
  forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) (after : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength Int) (after)) = 8)) (PreH2 : (ActionSlotBridge LeftAction (Znth t rows __default) after)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (k = cursor)) (PreH10 : ((k - 1) <= (n - k))) (PreH11 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text)))) (PreH12 : (1 < p)) (PreH13 : (p <= k)) (PreH14 : ((0 : Int) <= t)) (PreH15 : (t < (3 * n))) (PreH16 : ((0 : Int) <= (t + 1))) (PreH17 : ((t + 1) < (3 * n))) (PreH18 : (((t + (p - 1)) + ((2 * n) - 1)) < (3 * n))) (PreH19 : (t = ((@Zlength (Int × Int)) ((LeftWalkPlan (k) (p)))))) (PreH20 : (SolverOutputBridge (3 * n) (LeftWalkPlan (k) (p)) t out_before rows)) (PreH21 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH22 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 after)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "t" ) )) # Int |-> ((t + 1)))
  ** (charArray.full s n text)
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_11 : Prop :=
  forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (p <= 1)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (k = cursor)) (PreH9 : ((k - 1) <= (n - k))) (PreH10 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text)))) (PreH11 : (1 <= p)) (PreH12 : (p <= k)) (PreH13 : ((0 : Int) <= t)) (PreH14 : (t < (3 * n))) (PreH15 : (((t + (p - 1)) + ((2 * n) - 1)) < (3 * n))) (PreH16 : (t = ((@Zlength (Int × Int)) ((LeftWalkPlan (k) (p)))))) (PreH17 : (SolverOutputBridge (3 * n) (LeftWalkPlan (k) (p)) t out_before rows)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) ,
  ((( &( "p" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (charArray.full s n text)
  ** (charArray2.full out (3 * n) 8 rows)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_12 : Prop :=
  forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH6 : (n = ((@Zlength Int) (text)))) (PreH7 : (k = cursor)) (PreH8 : ((k - 1) <= (n - k))) (PreH9 : (1 <= p)) (PreH10 : (p <= n)) (PreH11 : ((0 : Int) <= t)) (PreH12 : (t < (3 * n))) (PreH13 : ((0 : Int) <= (t + 1))) (PreH14 : ((t + 1) < (3 * n))) (PreH15 : ((p < n) -> (((0 : Int) <= (t + 2)) ∧ ((t + 2) < (3 * n))))) (PreH16 : ((t + ((2 * (n - p)) + 1)) < (3 * n))) (PreH17 : (t = ((@Zlength (Int × Int)) (((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))))))) (PreH18 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text)))) (PreH19 : (SolverOutputBridge (3 * n) ((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))) t out_before rows)) (PreH20 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH21 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (charArray.full s n text)
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
  ** (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 (Znth t rows __default))
|--
  “ ((p - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (p - 1)) ”

noncomputable def solver_safety_wit_13 : Prop :=
  forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH6 : (n = ((@Zlength Int) (text)))) (PreH7 : (k = cursor)) (PreH8 : ((k - 1) <= (n - k))) (PreH9 : (1 <= p)) (PreH10 : (p <= n)) (PreH11 : ((0 : Int) <= t)) (PreH12 : (t < (3 * n))) (PreH13 : ((0 : Int) <= (t + 1))) (PreH14 : ((t + 1) < (3 * n))) (PreH15 : ((p < n) -> (((0 : Int) <= (t + 2)) ∧ ((t + 2) < (3 * n))))) (PreH16 : ((t + ((2 * (n - p)) + 1)) < (3 * n))) (PreH17 : (t = ((@Zlength (Int × Int)) (((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))))))) (PreH18 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text)))) (PreH19 : (SolverOutputBridge (3 * n) ((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))) t out_before rows)) (PreH20 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH21 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (charArray.full s n text)
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
  ** (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 (Znth t rows __default))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_14 : Prop :=
  forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH6 : (n = ((@Zlength Int) (text)))) (PreH7 : (k = cursor)) (PreH8 : ((k - 1) <= (n - k))) (PreH9 : (1 <= p)) (PreH10 : (p <= n)) (PreH11 : ((0 : Int) <= t)) (PreH12 : (t < (3 * n))) (PreH13 : ((0 : Int) <= (t + 1))) (PreH14 : ((t + 1) < (3 * n))) (PreH15 : ((p < n) -> (((0 : Int) <= (t + 2)) ∧ ((t + 2) < (3 * n))))) (PreH16 : ((t + ((2 * (n - p)) + 1)) < (3 * n))) (PreH17 : (t = ((@Zlength (Int × Int)) (((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))))))) (PreH18 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text)))) (PreH19 : (SolverOutputBridge (3 * n) ((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))) t out_before rows)) (PreH20 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH21 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (charArray.full s n text)
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
  ** (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 (Znth t rows __default))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_15 : Prop :=
  forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) (after : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength Int) (after)) = 8)) (PreH2 : (ActionSlotBridge (PrintAction ((Znth (p - 1) text (0 : Int)))) (Znth t rows __default) after)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (k = cursor)) (PreH10 : ((k - 1) <= (n - k))) (PreH11 : (1 <= p)) (PreH12 : (p <= n)) (PreH13 : ((0 : Int) <= t)) (PreH14 : (t < (3 * n))) (PreH15 : ((0 : Int) <= (t + 1))) (PreH16 : ((t + 1) < (3 * n))) (PreH17 : ((p < n) -> (((0 : Int) <= (t + 2)) ∧ ((t + 2) < (3 * n))))) (PreH18 : ((t + ((2 * (n - p)) + 1)) < (3 * n))) (PreH19 : (t = ((@Zlength (Int × Int)) (((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))))))) (PreH20 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text)))) (PreH21 : (SolverOutputBridge (3 * n) ((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))) t out_before rows)) (PreH22 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH23 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 after)
  ** (charArray.full s n text)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
|--
  “ ((t + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (t + 1)) ”

noncomputable def solver_safety_wit_16 : Prop :=
  forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) (after : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength Int) (after)) = 8)) (PreH2 : (ActionSlotBridge (PrintAction ((Znth (p - 1) text (0 : Int)))) (Znth t rows __default) after)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (k = cursor)) (PreH10 : ((k - 1) <= (n - k))) (PreH11 : (1 <= p)) (PreH12 : (p <= n)) (PreH13 : ((0 : Int) <= t)) (PreH14 : (t < (3 * n))) (PreH15 : ((0 : Int) <= (t + 1))) (PreH16 : ((t + 1) < (3 * n))) (PreH17 : ((p < n) -> (((0 : Int) <= (t + 2)) ∧ ((t + 2) < (3 * n))))) (PreH18 : ((t + ((2 * (n - p)) + 1)) < (3 * n))) (PreH19 : (t = ((@Zlength (Int × Int)) (((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))))))) (PreH20 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text)))) (PreH21 : (SolverOutputBridge (3 * n) ((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))) t out_before rows)) (PreH22 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH23 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 after)
  ** (charArray.full s n text)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_17 : Prop :=
  forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH6 : (n = ((@Zlength Int) (text)))) (PreH7 : (k = cursor)) (PreH8 : ((k - 1) <= (n - k))) (PreH9 : (1 <= p)) (PreH10 : (p < n)) (PreH11 : ((0 : Int) <= t)) (PreH12 : (t < (3 * n))) (PreH13 : ((0 : Int) <= (t + 1))) (PreH14 : ((t + 1) < (3 * n))) (PreH15 : ((t + (2 * (n - p))) < (3 * n))) (PreH16 : (t = ((@Zlength (Int × Int)) ((((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))) ++ ((PrintAction ((Znth (p - 1) text (0 : Int)))) :: (@List.nil (Int × Int)))))))) (PreH17 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text)))) (PreH18 : (SolverOutputBridge (3 * n) (((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))) ++ ((PrintAction ((Znth (p - 1) text (0 : Int)))) :: (@List.nil (Int × Int)))) t out_before rows)) (PreH19 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH20 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (charArray.full s n text)
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
  ** (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 (Znth t rows __default))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_18 : Prop :=
  forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) (after : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength Int) (after)) = 8)) (PreH2 : (ActionSlotBridge RightAction (Znth t rows __default) after)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (k = cursor)) (PreH10 : ((k - 1) <= (n - k))) (PreH11 : (1 <= p)) (PreH12 : (p < n)) (PreH13 : ((0 : Int) <= t)) (PreH14 : (t < (3 * n))) (PreH15 : ((0 : Int) <= (t + 1))) (PreH16 : ((t + 1) < (3 * n))) (PreH17 : ((t + (2 * (n - p))) < (3 * n))) (PreH18 : (t = ((@Zlength (Int × Int)) ((((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))) ++ ((PrintAction ((Znth (p - 1) text (0 : Int)))) :: (@List.nil (Int × Int)))))))) (PreH19 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text)))) (PreH20 : (SolverOutputBridge (3 * n) (((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))) ++ ((PrintAction ((Znth (p - 1) text (0 : Int)))) :: (@List.nil (Int × Int)))) t out_before rows)) (PreH21 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH22 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 after)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (charArray.full s n text)
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
|--
  “ ((t + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (t + 1)) ”

noncomputable def solver_safety_wit_19 : Prop :=
  forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) (after : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength Int) (after)) = 8)) (PreH2 : (ActionSlotBridge RightAction (Znth t rows __default) after)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (k = cursor)) (PreH10 : ((k - 1) <= (n - k))) (PreH11 : (1 <= p)) (PreH12 : (p < n)) (PreH13 : ((0 : Int) <= t)) (PreH14 : (t < (3 * n))) (PreH15 : ((0 : Int) <= (t + 1))) (PreH16 : ((t + 1) < (3 * n))) (PreH17 : ((t + (2 * (n - p))) < (3 * n))) (PreH18 : (t = ((@Zlength (Int × Int)) ((((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))) ++ ((PrintAction ((Znth (p - 1) text (0 : Int)))) :: (@List.nil (Int × Int)))))))) (PreH19 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text)))) (PreH20 : (SolverOutputBridge (3 * n) (((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))) ++ ((PrintAction ((Znth (p - 1) text (0 : Int)))) :: (@List.nil (Int × Int)))) t out_before rows)) (PreH21 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH22 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 after)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (charArray.full s n text)
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_20 : Prop :=
  forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) (after : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength Int) (after)) = 8)) (PreH2 : (ActionSlotBridge RightAction (Znth t rows __default) after)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (k = cursor)) (PreH10 : ((k - 1) <= (n - k))) (PreH11 : (1 <= p)) (PreH12 : (p < n)) (PreH13 : ((0 : Int) <= t)) (PreH14 : (t < (3 * n))) (PreH15 : ((0 : Int) <= (t + 1))) (PreH16 : ((t + 1) < (3 * n))) (PreH17 : ((t + (2 * (n - p))) < (3 * n))) (PreH18 : (t = ((@Zlength (Int × Int)) ((((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))) ++ ((PrintAction ((Znth (p - 1) text (0 : Int)))) :: (@List.nil (Int × Int)))))))) (PreH19 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text)))) (PreH20 : (SolverOutputBridge (3 * n) (((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))) ++ ((PrintAction ((Znth (p - 1) text (0 : Int)))) :: (@List.nil (Int × Int)))) t out_before rows)) (PreH21 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH22 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 after)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "t" ) )) # Int |-> ((t + 1)))
  ** (charArray.full s n text)
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
|--
  “ ((p + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (p + 1)) ”

noncomputable def solver_safety_wit_21 : Prop :=
  forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) (after : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength Int) (after)) = 8)) (PreH2 : (ActionSlotBridge RightAction (Znth t rows __default) after)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (k = cursor)) (PreH10 : ((k - 1) <= (n - k))) (PreH11 : (1 <= p)) (PreH12 : (p < n)) (PreH13 : ((0 : Int) <= t)) (PreH14 : (t < (3 * n))) (PreH15 : ((0 : Int) <= (t + 1))) (PreH16 : ((t + 1) < (3 * n))) (PreH17 : ((t + (2 * (n - p))) < (3 * n))) (PreH18 : (t = ((@Zlength (Int × Int)) ((((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))) ++ ((PrintAction ((Znth (p - 1) text (0 : Int)))) :: (@List.nil (Int × Int)))))))) (PreH19 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text)))) (PreH20 : (SolverOutputBridge (3 * n) (((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))) ++ ((PrintAction ((Znth (p - 1) text (0 : Int)))) :: (@List.nil (Int × Int)))) t out_before rows)) (PreH21 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH22 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 after)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "t" ) )) # Int |-> ((t + 1)))
  ** (charArray.full s n text)
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_22 : Prop :=
  forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) (after : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (p >= n)) (PreH2 : (((@Zlength Int) (after)) = 8)) (PreH3 : (ActionSlotBridge (PrintAction ((Znth (p - 1) text (0 : Int)))) (Znth t rows __default) after)) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : (k = cursor)) (PreH11 : ((k - 1) <= (n - k))) (PreH12 : (1 <= p)) (PreH13 : (p <= n)) (PreH14 : ((0 : Int) <= t)) (PreH15 : (t < (3 * n))) (PreH16 : ((0 : Int) <= (t + 1))) (PreH17 : ((t + 1) < (3 * n))) (PreH18 : ((p < n) -> (((0 : Int) <= (t + 2)) ∧ ((t + 2) < (3 * n))))) (PreH19 : ((t + ((2 * (n - p)) + 1)) < (3 * n))) (PreH20 : (t = ((@Zlength (Int × Int)) (((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))))))) (PreH21 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text)))) (PreH22 : (SolverOutputBridge (3 * n) ((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))) t out_before rows)) (PreH23 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH24 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 after)
  ** (charArray.full s n text)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "t" ) )) # Int |-> ((t + 1)))
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
|--
  “ ((p + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (p + 1)) ”

noncomputable def solver_safety_wit_23 : Prop :=
  forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) (after : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (p >= n)) (PreH2 : (((@Zlength Int) (after)) = 8)) (PreH3 : (ActionSlotBridge (PrintAction ((Znth (p - 1) text (0 : Int)))) (Znth t rows __default) after)) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : (k = cursor)) (PreH11 : ((k - 1) <= (n - k))) (PreH12 : (1 <= p)) (PreH13 : (p <= n)) (PreH14 : ((0 : Int) <= t)) (PreH15 : (t < (3 * n))) (PreH16 : ((0 : Int) <= (t + 1))) (PreH17 : ((t + 1) < (3 * n))) (PreH18 : ((p < n) -> (((0 : Int) <= (t + 2)) ∧ ((t + 2) < (3 * n))))) (PreH19 : ((t + ((2 * (n - p)) + 1)) < (3 * n))) (PreH20 : (t = ((@Zlength (Int × Int)) (((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))))))) (PreH21 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text)))) (PreH22 : (SolverOutputBridge (3 * n) ((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))) t out_before rows)) (PreH23 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH24 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 after)
  ** (charArray.full s n text)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "t" ) )) # Int |-> ((t + 1)))
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_24 : Prop :=
  forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH6 : (n = ((@Zlength Int) (text)))) (PreH7 : (k = cursor)) (PreH8 : ((k - 1) > (n - k))) (PreH9 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text)))) (PreH10 : (k <= p)) (PreH11 : (p < n)) (PreH12 : ((0 : Int) <= t)) (PreH13 : (t < (3 * n))) (PreH14 : ((0 : Int) <= (t + 1))) (PreH15 : ((t + 1) < (3 * n))) (PreH16 : (((t + (n - p)) + ((2 * n) - 1)) < (3 * n))) (PreH17 : (t = ((@Zlength (Int × Int)) ((RightWalkPlan (k) (p)))))) (PreH18 : (SolverOutputBridge (3 * n) (RightWalkPlan (k) (p)) t out_before rows)) (PreH19 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH20 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (charArray.full s n text)
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
  ** (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 (Znth t rows __default))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_25 : Prop :=
  forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) (after : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength Int) (after)) = 8)) (PreH2 : (ActionSlotBridge RightAction (Znth t rows __default) after)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (k = cursor)) (PreH10 : ((k - 1) > (n - k))) (PreH11 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text)))) (PreH12 : (k <= p)) (PreH13 : (p < n)) (PreH14 : ((0 : Int) <= t)) (PreH15 : (t < (3 * n))) (PreH16 : ((0 : Int) <= (t + 1))) (PreH17 : ((t + 1) < (3 * n))) (PreH18 : (((t + (n - p)) + ((2 * n) - 1)) < (3 * n))) (PreH19 : (t = ((@Zlength (Int × Int)) ((RightWalkPlan (k) (p)))))) (PreH20 : (SolverOutputBridge (3 * n) (RightWalkPlan (k) (p)) t out_before rows)) (PreH21 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH22 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 after)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (charArray.full s n text)
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
|--
  “ ((t + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (t + 1)) ”

noncomputable def solver_safety_wit_26 : Prop :=
  forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) (after : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength Int) (after)) = 8)) (PreH2 : (ActionSlotBridge RightAction (Znth t rows __default) after)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (k = cursor)) (PreH10 : ((k - 1) > (n - k))) (PreH11 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text)))) (PreH12 : (k <= p)) (PreH13 : (p < n)) (PreH14 : ((0 : Int) <= t)) (PreH15 : (t < (3 * n))) (PreH16 : ((0 : Int) <= (t + 1))) (PreH17 : ((t + 1) < (3 * n))) (PreH18 : (((t + (n - p)) + ((2 * n) - 1)) < (3 * n))) (PreH19 : (t = ((@Zlength (Int × Int)) ((RightWalkPlan (k) (p)))))) (PreH20 : (SolverOutputBridge (3 * n) (RightWalkPlan (k) (p)) t out_before rows)) (PreH21 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH22 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 after)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (charArray.full s n text)
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_27 : Prop :=
  forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) (after : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength Int) (after)) = 8)) (PreH2 : (ActionSlotBridge RightAction (Znth t rows __default) after)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (k = cursor)) (PreH10 : ((k - 1) > (n - k))) (PreH11 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text)))) (PreH12 : (k <= p)) (PreH13 : (p < n)) (PreH14 : ((0 : Int) <= t)) (PreH15 : (t < (3 * n))) (PreH16 : ((0 : Int) <= (t + 1))) (PreH17 : ((t + 1) < (3 * n))) (PreH18 : (((t + (n - p)) + ((2 * n) - 1)) < (3 * n))) (PreH19 : (t = ((@Zlength (Int × Int)) ((RightWalkPlan (k) (p)))))) (PreH20 : (SolverOutputBridge (3 * n) (RightWalkPlan (k) (p)) t out_before rows)) (PreH21 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH22 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 after)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "t" ) )) # Int |-> ((t + 1)))
  ** (charArray.full s n text)
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
|--
  “ ((p + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (p + 1)) ”

noncomputable def solver_safety_wit_28 : Prop :=
  forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) (after : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength Int) (after)) = 8)) (PreH2 : (ActionSlotBridge RightAction (Znth t rows __default) after)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (k = cursor)) (PreH10 : ((k - 1) > (n - k))) (PreH11 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text)))) (PreH12 : (k <= p)) (PreH13 : (p < n)) (PreH14 : ((0 : Int) <= t)) (PreH15 : (t < (3 * n))) (PreH16 : ((0 : Int) <= (t + 1))) (PreH17 : ((t + 1) < (3 * n))) (PreH18 : (((t + (n - p)) + ((2 * n) - 1)) < (3 * n))) (PreH19 : (t = ((@Zlength (Int × Int)) ((RightWalkPlan (k) (p)))))) (PreH20 : (SolverOutputBridge (3 * n) (RightWalkPlan (k) (p)) t out_before rows)) (PreH21 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH22 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 after)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "t" ) )) # Int |-> ((t + 1)))
  ** (charArray.full s n text)
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_29 : Prop :=
  forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH6 : (n = ((@Zlength Int) (text)))) (PreH7 : (k = cursor)) (PreH8 : ((k - 1) > (n - k))) (PreH9 : ((0 : Int) <= p)) (PreH10 : (p <= n)) (PreH11 : ((0 : Int) <= t)) (PreH12 : (t < (3 * n))) (PreH13 : ((p > (0 : Int)) -> ((t + ((2 * p) - 1)) < (3 * n)))) (PreH14 : (t = ((@Zlength (Int × Int)) (((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))))))) (PreH15 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text)))) (PreH16 : (SolverOutputBridge (3 * n) ((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))) t out_before rows)) (PreH17 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (charArray.full s n text)
  ** (charArray2.full out (3 * n) 8 rows)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_30 : Prop :=
  forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH6 : (n = ((@Zlength Int) (text)))) (PreH7 : (k = cursor)) (PreH8 : ((k - 1) > (n - k))) (PreH9 : (1 <= p)) (PreH10 : (p <= n)) (PreH11 : ((0 : Int) <= t)) (PreH12 : (t < (3 * n))) (PreH13 : ((0 : Int) <= (t + 1))) (PreH14 : ((t + 1) < (3 * n))) (PreH15 : ((p > 1) -> (((0 : Int) <= (t + 2)) ∧ ((t + 2) < (3 * n))))) (PreH16 : ((t + ((2 * p) - 1)) < (3 * n))) (PreH17 : (t = ((@Zlength (Int × Int)) (((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))))))) (PreH18 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text)))) (PreH19 : (SolverOutputBridge (3 * n) ((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))) t out_before rows)) (PreH20 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH21 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (charArray.full s n text)
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
  ** (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 (Znth t rows __default))
|--
  “ ((p - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (p - 1)) ”

noncomputable def solver_safety_wit_31 : Prop :=
  forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH6 : (n = ((@Zlength Int) (text)))) (PreH7 : (k = cursor)) (PreH8 : ((k - 1) > (n - k))) (PreH9 : (1 <= p)) (PreH10 : (p <= n)) (PreH11 : ((0 : Int) <= t)) (PreH12 : (t < (3 * n))) (PreH13 : ((0 : Int) <= (t + 1))) (PreH14 : ((t + 1) < (3 * n))) (PreH15 : ((p > 1) -> (((0 : Int) <= (t + 2)) ∧ ((t + 2) < (3 * n))))) (PreH16 : ((t + ((2 * p) - 1)) < (3 * n))) (PreH17 : (t = ((@Zlength (Int × Int)) (((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))))))) (PreH18 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text)))) (PreH19 : (SolverOutputBridge (3 * n) ((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))) t out_before rows)) (PreH20 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH21 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (charArray.full s n text)
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
  ** (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 (Znth t rows __default))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_32 : Prop :=
  forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH6 : (n = ((@Zlength Int) (text)))) (PreH7 : (k = cursor)) (PreH8 : ((k - 1) > (n - k))) (PreH9 : (1 <= p)) (PreH10 : (p <= n)) (PreH11 : ((0 : Int) <= t)) (PreH12 : (t < (3 * n))) (PreH13 : ((0 : Int) <= (t + 1))) (PreH14 : ((t + 1) < (3 * n))) (PreH15 : ((p > 1) -> (((0 : Int) <= (t + 2)) ∧ ((t + 2) < (3 * n))))) (PreH16 : ((t + ((2 * p) - 1)) < (3 * n))) (PreH17 : (t = ((@Zlength (Int × Int)) (((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))))))) (PreH18 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text)))) (PreH19 : (SolverOutputBridge (3 * n) ((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))) t out_before rows)) (PreH20 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH21 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (charArray.full s n text)
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
  ** (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 (Znth t rows __default))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_33 : Prop :=
  forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) (after : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength Int) (after)) = 8)) (PreH2 : (ActionSlotBridge (PrintAction ((Znth (p - 1) text (0 : Int)))) (Znth t rows __default) after)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (k = cursor)) (PreH10 : ((k - 1) > (n - k))) (PreH11 : (1 <= p)) (PreH12 : (p <= n)) (PreH13 : ((0 : Int) <= t)) (PreH14 : (t < (3 * n))) (PreH15 : ((0 : Int) <= (t + 1))) (PreH16 : ((t + 1) < (3 * n))) (PreH17 : ((p > 1) -> (((0 : Int) <= (t + 2)) ∧ ((t + 2) < (3 * n))))) (PreH18 : ((t + ((2 * p) - 1)) < (3 * n))) (PreH19 : (t = ((@Zlength (Int × Int)) (((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))))))) (PreH20 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text)))) (PreH21 : (SolverOutputBridge (3 * n) ((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))) t out_before rows)) (PreH22 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH23 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 after)
  ** (charArray.full s n text)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
|--
  “ ((t + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (t + 1)) ”

noncomputable def solver_safety_wit_34 : Prop :=
  forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) (after : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength Int) (after)) = 8)) (PreH2 : (ActionSlotBridge (PrintAction ((Znth (p - 1) text (0 : Int)))) (Znth t rows __default) after)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (k = cursor)) (PreH10 : ((k - 1) > (n - k))) (PreH11 : (1 <= p)) (PreH12 : (p <= n)) (PreH13 : ((0 : Int) <= t)) (PreH14 : (t < (3 * n))) (PreH15 : ((0 : Int) <= (t + 1))) (PreH16 : ((t + 1) < (3 * n))) (PreH17 : ((p > 1) -> (((0 : Int) <= (t + 2)) ∧ ((t + 2) < (3 * n))))) (PreH18 : ((t + ((2 * p) - 1)) < (3 * n))) (PreH19 : (t = ((@Zlength (Int × Int)) (((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))))))) (PreH20 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text)))) (PreH21 : (SolverOutputBridge (3 * n) ((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))) t out_before rows)) (PreH22 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH23 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 after)
  ** (charArray.full s n text)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_35 : Prop :=
  forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) (after : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength Int) (after)) = 8)) (PreH2 : (ActionSlotBridge (PrintAction ((Znth (p - 1) text (0 : Int)))) (Znth t rows __default) after)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (k = cursor)) (PreH10 : ((k - 1) > (n - k))) (PreH11 : (1 <= p)) (PreH12 : (p <= n)) (PreH13 : ((0 : Int) <= t)) (PreH14 : (t < (3 * n))) (PreH15 : ((0 : Int) <= (t + 1))) (PreH16 : ((t + 1) < (3 * n))) (PreH17 : ((p > 1) -> (((0 : Int) <= (t + 2)) ∧ ((t + 2) < (3 * n))))) (PreH18 : ((t + ((2 * p) - 1)) < (3 * n))) (PreH19 : (t = ((@Zlength (Int × Int)) (((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))))))) (PreH20 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text)))) (PreH21 : (SolverOutputBridge (3 * n) ((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))) t out_before rows)) (PreH22 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH23 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 after)
  ** (charArray.full s n text)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "t" ) )) # Int |-> ((t + 1)))
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_36 : Prop :=
  forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH6 : (n = ((@Zlength Int) (text)))) (PreH7 : (k = cursor)) (PreH8 : ((k - 1) > (n - k))) (PreH9 : (1 < p)) (PreH10 : (p <= n)) (PreH11 : ((0 : Int) <= t)) (PreH12 : (t < (3 * n))) (PreH13 : ((0 : Int) <= (t + 1))) (PreH14 : ((t + 1) < (3 * n))) (PreH15 : ((t + (2 * (p - 1))) < (3 * n))) (PreH16 : (t = ((@Zlength (Int × Int)) ((((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))) ++ ((PrintAction ((Znth (p - 1) text (0 : Int)))) :: (@List.nil (Int × Int)))))))) (PreH17 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text)))) (PreH18 : (SolverOutputBridge (3 * n) (((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))) ++ ((PrintAction ((Znth (p - 1) text (0 : Int)))) :: (@List.nil (Int × Int)))) t out_before rows)) (PreH19 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH20 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (charArray.full s n text)
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
  ** (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 (Znth t rows __default))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_37 : Prop :=
  forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) (after : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength Int) (after)) = 8)) (PreH2 : (ActionSlotBridge LeftAction (Znth t rows __default) after)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (k = cursor)) (PreH10 : ((k - 1) > (n - k))) (PreH11 : (1 < p)) (PreH12 : (p <= n)) (PreH13 : ((0 : Int) <= t)) (PreH14 : (t < (3 * n))) (PreH15 : ((0 : Int) <= (t + 1))) (PreH16 : ((t + 1) < (3 * n))) (PreH17 : ((t + (2 * (p - 1))) < (3 * n))) (PreH18 : (t = ((@Zlength (Int × Int)) ((((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))) ++ ((PrintAction ((Znth (p - 1) text (0 : Int)))) :: (@List.nil (Int × Int)))))))) (PreH19 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text)))) (PreH20 : (SolverOutputBridge (3 * n) (((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))) ++ ((PrintAction ((Znth (p - 1) text (0 : Int)))) :: (@List.nil (Int × Int)))) t out_before rows)) (PreH21 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH22 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 after)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (charArray.full s n text)
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
|--
  “ ((t + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (t + 1)) ”

noncomputable def solver_safety_wit_38 : Prop :=
  forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) (after : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength Int) (after)) = 8)) (PreH2 : (ActionSlotBridge LeftAction (Znth t rows __default) after)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (k = cursor)) (PreH10 : ((k - 1) > (n - k))) (PreH11 : (1 < p)) (PreH12 : (p <= n)) (PreH13 : ((0 : Int) <= t)) (PreH14 : (t < (3 * n))) (PreH15 : ((0 : Int) <= (t + 1))) (PreH16 : ((t + 1) < (3 * n))) (PreH17 : ((t + (2 * (p - 1))) < (3 * n))) (PreH18 : (t = ((@Zlength (Int × Int)) ((((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))) ++ ((PrintAction ((Znth (p - 1) text (0 : Int)))) :: (@List.nil (Int × Int)))))))) (PreH19 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text)))) (PreH20 : (SolverOutputBridge (3 * n) (((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))) ++ ((PrintAction ((Znth (p - 1) text (0 : Int)))) :: (@List.nil (Int × Int)))) t out_before rows)) (PreH21 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH22 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 after)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (charArray.full s n text)
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_39 : Prop :=
  forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) (after : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength Int) (after)) = 8)) (PreH2 : (ActionSlotBridge LeftAction (Znth t rows __default) after)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (k = cursor)) (PreH10 : ((k - 1) > (n - k))) (PreH11 : (1 < p)) (PreH12 : (p <= n)) (PreH13 : ((0 : Int) <= t)) (PreH14 : (t < (3 * n))) (PreH15 : ((0 : Int) <= (t + 1))) (PreH16 : ((t + 1) < (3 * n))) (PreH17 : ((t + (2 * (p - 1))) < (3 * n))) (PreH18 : (t = ((@Zlength (Int × Int)) ((((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))) ++ ((PrintAction ((Znth (p - 1) text (0 : Int)))) :: (@List.nil (Int × Int)))))))) (PreH19 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text)))) (PreH20 : (SolverOutputBridge (3 * n) (((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))) ++ ((PrintAction ((Znth (p - 1) text (0 : Int)))) :: (@List.nil (Int × Int)))) t out_before rows)) (PreH21 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH22 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 after)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "t" ) )) # Int |-> ((t + 1)))
  ** (charArray.full s n text)
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
|--
  “ ((p - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (p - 1)) ”

noncomputable def solver_safety_wit_40 : Prop :=
  forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) (after : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength Int) (after)) = 8)) (PreH2 : (ActionSlotBridge LeftAction (Znth t rows __default) after)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (k = cursor)) (PreH10 : ((k - 1) > (n - k))) (PreH11 : (1 < p)) (PreH12 : (p <= n)) (PreH13 : ((0 : Int) <= t)) (PreH14 : (t < (3 * n))) (PreH15 : ((0 : Int) <= (t + 1))) (PreH16 : ((t + 1) < (3 * n))) (PreH17 : ((t + (2 * (p - 1))) < (3 * n))) (PreH18 : (t = ((@Zlength (Int × Int)) ((((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))) ++ ((PrintAction ((Znth (p - 1) text (0 : Int)))) :: (@List.nil (Int × Int)))))))) (PreH19 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text)))) (PreH20 : (SolverOutputBridge (3 * n) (((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))) ++ ((PrintAction ((Znth (p - 1) text (0 : Int)))) :: (@List.nil (Int × Int)))) t out_before rows)) (PreH21 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH22 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 after)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "t" ) )) # Int |-> ((t + 1)))
  ** (charArray.full s n text)
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_41 : Prop :=
  forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) (after : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (p <= 1)) (PreH2 : (((@Zlength Int) (after)) = 8)) (PreH3 : (ActionSlotBridge (PrintAction ((Znth (p - 1) text (0 : Int)))) (Znth t rows __default) after)) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : (k = cursor)) (PreH11 : ((k - 1) > (n - k))) (PreH12 : (1 <= p)) (PreH13 : (p <= n)) (PreH14 : ((0 : Int) <= t)) (PreH15 : (t < (3 * n))) (PreH16 : ((0 : Int) <= (t + 1))) (PreH17 : ((t + 1) < (3 * n))) (PreH18 : ((p > 1) -> (((0 : Int) <= (t + 2)) ∧ ((t + 2) < (3 * n))))) (PreH19 : ((t + ((2 * p) - 1)) < (3 * n))) (PreH20 : (t = ((@Zlength (Int × Int)) (((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))))))) (PreH21 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text)))) (PreH22 : (SolverOutputBridge (3 * n) ((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))) t out_before rows)) (PreH23 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH24 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 after)
  ** (charArray.full s n text)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "t" ) )) # Int |-> ((t + 1)))
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
|--
  “ ((p - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (p - 1)) ”

noncomputable def solver_safety_wit_42 : Prop :=
  forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) (after : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (p <= 1)) (PreH2 : (((@Zlength Int) (after)) = 8)) (PreH3 : (ActionSlotBridge (PrintAction ((Znth (p - 1) text (0 : Int)))) (Znth t rows __default) after)) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : (k = cursor)) (PreH11 : ((k - 1) > (n - k))) (PreH12 : (1 <= p)) (PreH13 : (p <= n)) (PreH14 : ((0 : Int) <= t)) (PreH15 : (t < (3 * n))) (PreH16 : ((0 : Int) <= (t + 1))) (PreH17 : ((t + 1) < (3 * n))) (PreH18 : ((p > 1) -> (((0 : Int) <= (t + 2)) ∧ ((t + 2) < (3 * n))))) (PreH19 : ((t + ((2 * p) - 1)) < (3 * n))) (PreH20 : (t = ((@Zlength (Int × Int)) (((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))))))) (PreH21 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text)))) (PreH22 : (SolverOutputBridge (3 * n) ((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))) t out_before rows)) (PreH23 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH24 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 after)
  ** (charArray.full s n text)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "t" ) )) # Int |-> ((t + 1)))
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 : Prop :=
  (
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((k - 1) <= (n - k))) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((((((65 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 90)) ∨ ((48 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 57))) ∨ ((Znth i text (0 : Int)) = 46)) ∨ ((Znth i text (0 : Int)) = 33)) ∨ ((Znth i text (0 : Int)) = 44)) ∨ ((Znth i text (0 : Int)) = 63)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (k = cursor)) (PreH9 : (((@Zlength (List Int)) (out_before)) = (3 * n))) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i out_before __default))) = 8))) ,
  (charArray.full s n text)
  ** (charArray2.full out (3 * n) 8 out_before)
|--
  EX rows : (List (List Int)),
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (k = cursor) ” &&
  “ ((k - 1) <= (n - k)) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text))) ” &&
  “ (1 <= k) ” &&
  “ (k <= k) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) < (3 * n)) ” &&
  “ ((((0 : Int) + (k - 1)) + ((2 * n) - 1)) < (3 * n)) ” &&
  “ ((0 : Int) = ((@Zlength (Int × Int)) ((LeftWalkPlan (k) (k))))) ” &&
  “ (SolverOutputBridge (3 * n) (LeftWalkPlan (k) (k)) (0 : Int) out_before rows) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8)) ”
  &&  (charArray.full s n text)
  ** (charArray2.full out (3 * n) 8 rows)
) ∨
(
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (n : Int) (k : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((k - 1) <= (n - k))) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((((((65 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 90)) ∨ ((48 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 57))) ∨ ((Znth i text (0 : Int)) = 46)) ∨ ((Znth i text (0 : Int)) = 33)) ∨ ((Znth i text (0 : Int)) = 44)) ∨ ((Znth i text (0 : Int)) = 63)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (k = cursor)) (PreH9 : (((@Zlength (List Int)) (out_before)) = (3 * n))) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i out_before __default))) = 8))) ,
  TT && emp 
|--
  “ (SolverOutputBridge (3 * n) (LeftWalkPlan (cursor) (cursor)) (0 : Int) out_before out_before) ” &&
  “ ((0 : Int) = ((@Zlength (Int × Int)) ((LeftWalkPlan (cursor) (cursor))))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  cursor text (LeftFirstPlan (cursor) (text))) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 : Prop :=
  forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (n : Int) (k : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((k - 1) <= (n - k))) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((((((65 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 90)) ∨ ((48 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 57))) ∨ ((Znth i text (0 : Int)) = 46)) ∨ ((Znth i text (0 : Int)) = 33)) ∨ ((Znth i text (0 : Int)) = 44)) ∨ ((Znth i text (0 : Int)) = 63)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (k = cursor)) (PreH9 : (((@Zlength (List Int)) (out_before)) = (3 * n))) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i out_before __default))) = 8))) ,
  (SolverOutputBridge (3 * n) (LeftWalkPlan (cursor) (cursor)) (0 : Int) out_before out_before)

noncomputable def solver_entail_wit_1_split_goal_2 : Prop :=
  forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (n : Int) (k : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((k - 1) <= (n - k))) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((((((65 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 90)) ∨ ((48 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 57))) ∨ ((Znth i text (0 : Int)) = 46)) ∨ ((Znth i text (0 : Int)) = 33)) ∨ ((Znth i text (0 : Int)) = 44)) ∨ ((Znth i text (0 : Int)) = 63)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (k = cursor)) (PreH9 : (((@Zlength (List Int)) (out_before)) = (3 * n))) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i out_before __default))) = 8))) ,
  ((0 : Int) = ((@Zlength (Int × Int)) ((LeftWalkPlan (cursor) (cursor)))))

noncomputable def solver_entail_wit_1_split_goal_3 : Prop :=
  forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (n : Int) (k : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((k - 1) <= (n - k))) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((((((65 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 90)) ∨ ((48 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 57))) ∨ ((Znth i text (0 : Int)) = 46)) ∨ ((Znth i text (0 : Int)) = 33)) ∨ ((Znth i text (0 : Int)) = 44)) ∨ ((Znth i text (0 : Int)) = 63)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (k = cursor)) (PreH9 : (((@Zlength (List Int)) (out_before)) = (3 * n))) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i out_before __default))) = 8))) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  cursor text (LeftFirstPlan (cursor) (text)))

noncomputable def solver_entail_wit_2 : Prop :=
  (
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (p > 1)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (k = cursor)) (PreH9 : ((k - 1) <= (n - k))) (PreH10 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text)))) (PreH11 : (1 <= p)) (PreH12 : (p <= k)) (PreH13 : ((0 : Int) <= t)) (PreH14 : (t < (3 * n))) (PreH15 : (((t + (p - 1)) + ((2 * n) - 1)) < (3 * n))) (PreH16 : (t = ((@Zlength (Int × Int)) ((LeftWalkPlan (k) (p)))))) (PreH17 : (SolverOutputBridge (3 * n) (LeftWalkPlan (k) (p)) t out_before rows)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) ,
  (charArray.full s n text)
  ** (charArray2.full out (3 * n) 8 rows)
|--
  EX rows_2 : (List (List Int)),
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (k = cursor) ” &&
  “ ((k - 1) <= (n - k)) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text))) ” &&
  “ (1 < p) ” &&
  “ (p <= k) ” &&
  “ ((0 : Int) <= t) ” &&
  “ (t < (3 * n)) ” &&
  “ ((0 : Int) <= (t + 1)) ” &&
  “ ((t + 1) < (3 * n)) ” &&
  “ (((t + (p - 1)) + ((2 * n) - 1)) < (3 * n)) ” &&
  “ (t = ((@Zlength (Int × Int)) ((LeftWalkPlan (k) (p))))) ” &&
  “ (SolverOutputBridge (3 * n) (LeftWalkPlan (k) (p)) t out_before rows_2) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows_2 __default))) = 8)) ” &&
  “ (((@Zlength Int) ((Znth t rows_2 __default))) = 8) ”
  &&  (charArray.full s n text)
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows_2)
  ** (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 (Znth t rows_2 __default))
) ∨
(
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (p > 1)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (k = cursor)) (PreH9 : ((k - 1) <= (n - k))) (PreH10 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text)))) (PreH11 : (1 <= p)) (PreH12 : (p <= k)) (PreH13 : ((0 : Int) <= t)) (PreH14 : (t < (3 * n))) (PreH15 : (((t + (p - 1)) + ((2 * n) - 1)) < (3 * n))) (PreH16 : (t = ((@Zlength (Int × Int)) ((LeftWalkPlan (k) (p)))))) (PreH17 : (SolverOutputBridge (3 * n) (LeftWalkPlan (k) (p)) t out_before rows)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) ,
  (charArray2.full out (3 * n) 8 rows)
|--
  EX rows_2 : (List (List Int)),
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (k = cursor) ” &&
  “ ((k - 1) <= (n - k)) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text))) ” &&
  “ (1 < p) ” &&
  “ (p <= k) ” &&
  “ ((0 : Int) <= t) ” &&
  “ (t < (3 * n)) ” &&
  “ ((0 : Int) <= (t + 1)) ” &&
  “ ((t + 1) < (3 * n)) ” &&
  “ (((t + (p - 1)) + ((2 * n) - 1)) < (3 * n)) ” &&
  “ (t = ((@Zlength (Int × Int)) ((LeftWalkPlan (k) (p))))) ” &&
  “ (SolverOutputBridge (3 * n) (LeftWalkPlan (k) (p)) t out_before rows_2) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows_2 __default))) = 8)) ” &&
  “ (((@Zlength Int) ((Znth t rows_2 __default))) = 8) ”
  &&  (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows_2)
  ** (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 (Znth t rows_2 __default))
)

noncomputable def solver_entail_wit_3 : Prop :=
  (
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) (after : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength Int) (after)) = 8)) (PreH2 : (ActionSlotBridge LeftAction (Znth t rows __default) after)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (k = cursor)) (PreH10 : ((k - 1) <= (n - k))) (PreH11 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text)))) (PreH12 : (1 < p)) (PreH13 : (p <= k)) (PreH14 : ((0 : Int) <= t)) (PreH15 : (t < (3 * n))) (PreH16 : ((0 : Int) <= (t + 1))) (PreH17 : ((t + 1) < (3 * n))) (PreH18 : (((t + (p - 1)) + ((2 * n) - 1)) < (3 * n))) (PreH19 : (t = ((@Zlength (Int × Int)) ((LeftWalkPlan (k) (p)))))) (PreH20 : (SolverOutputBridge (3 * n) (LeftWalkPlan (k) (p)) t out_before rows)) (PreH21 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH22 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 after)
  ** (charArray.full s n text)
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
|--
  EX rows_2 : (List (List Int)),
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (k = cursor) ” &&
  “ ((k - 1) <= (n - k)) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text))) ” &&
  “ (1 <= (p - 1)) ” &&
  “ ((p - 1) <= k) ” &&
  “ ((0 : Int) <= (t + 1)) ” &&
  “ ((t + 1) < (3 * n)) ” &&
  “ ((((t + 1) + ((p - 1) - 1)) + ((2 * n) - 1)) < (3 * n)) ” &&
  “ ((t + 1) = ((@Zlength (Int × Int)) ((LeftWalkPlan (k) ((p - 1)))))) ” &&
  “ (SolverOutputBridge (3 * n) (LeftWalkPlan (k) ((p - 1))) (t + 1) out_before rows_2) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows_2 __default))) = 8)) ”
  &&  (charArray.full s n text)
  ** (charArray2.full out (3 * n) 8 rows_2)
) ∨
(
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) (after : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength Int) (after)) = 8)) (PreH2 : (ActionSlotBridge LeftAction (Znth t rows __default) after)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (k = cursor)) (PreH10 : ((k - 1) <= (n - k))) (PreH11 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text)))) (PreH12 : (1 < p)) (PreH13 : (p <= k)) (PreH14 : ((0 : Int) <= t)) (PreH15 : (t < (3 * n))) (PreH16 : ((0 : Int) <= (t + 1))) (PreH17 : ((t + 1) < (3 * n))) (PreH18 : (((t + (p - 1)) + ((2 * n) - 1)) < (3 * n))) (PreH19 : (t = ((@Zlength (Int × Int)) ((LeftWalkPlan (k) (p)))))) (PreH20 : (SolverOutputBridge (3 * n) (LeftWalkPlan (k) (p)) t out_before rows)) (PreH21 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH22 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 after)
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
|--
  EX rows_2 : (List (List Int)),
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (k = cursor) ” &&
  “ ((k - 1) <= (n - k)) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text))) ” &&
  “ (1 <= (p - 1)) ” &&
  “ ((p - 1) <= k) ” &&
  “ ((0 : Int) <= (t + 1)) ” &&
  “ ((t + 1) < (3 * n)) ” &&
  “ ((((t + 1) + ((p - 1) - 1)) + ((2 * n) - 1)) < (3 * n)) ” &&
  “ ((t + 1) = ((@Zlength (Int × Int)) ((LeftWalkPlan (k) ((p - 1)))))) ” &&
  “ (SolverOutputBridge (3 * n) (LeftWalkPlan (k) ((p - 1))) (t + 1) out_before rows_2) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows_2 __default))) = 8)) ”
  &&  (charArray2.full out (3 * n) 8 rows_2)
)

noncomputable def solver_entail_wit_4 : Prop :=
  (
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (p <= 1)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (k = cursor)) (PreH9 : ((k - 1) <= (n - k))) (PreH10 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text)))) (PreH11 : (1 <= p)) (PreH12 : (p <= k)) (PreH13 : ((0 : Int) <= t)) (PreH14 : (t < (3 * n))) (PreH15 : (((t + (p - 1)) + ((2 * n) - 1)) < (3 * n))) (PreH16 : (t = ((@Zlength (Int × Int)) ((LeftWalkPlan (k) (p)))))) (PreH17 : (SolverOutputBridge (3 * n) (LeftWalkPlan (k) (p)) t out_before rows)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) ,
  (charArray.full s n text)
  ** (charArray2.full out (3 * n) 8 rows)
|--
  EX rows_2 : (List (List Int)),
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (k = cursor) ” &&
  “ ((k - 1) <= (n - k)) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (n + 1)) ” &&
  “ ((0 : Int) <= t) ” &&
  “ (t < (3 * n)) ” &&
  “ ((1 <= n) -> ((t + ((2 * (n - 1)) + 1)) < (3 * n))) ” &&
  “ (t = ((@Zlength (Int × Int)) (((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (1)))))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text))) ” &&
  “ (SolverOutputBridge (3 * n) ((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (1))) t out_before rows_2) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows_2 __default))) = 8)) ”
  &&  (charArray.full s n text)
  ** (charArray2.full out (3 * n) 8 rows_2)
) ∨
(
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (n : Int) (k : Int) (rows : (List (List Int))) (p : Int) (t : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (p <= 1)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (k = cursor)) (PreH9 : ((k - 1) <= (n - k))) (PreH10 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text)))) (PreH11 : (1 <= p)) (PreH12 : (p <= k)) (PreH13 : ((0 : Int) <= t)) (PreH14 : (t < (3 * n))) (PreH15 : (((t + (p - 1)) + ((2 * n) - 1)) < (3 * n))) (PreH16 : (t = ((@Zlength (Int × Int)) ((LeftWalkPlan (k) (p)))))) (PreH17 : (SolverOutputBridge (3 * n) (LeftWalkPlan (k) (p)) t out_before rows)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) ,
  TT && emp 
|--
  “ (SolverOutputBridge (3 * n) ((LeftWalkPlan (cursor) (1)) ++ (ForwardSweepPlan (text) (1))) t out_before rows) ” &&
  “ (t = ((@Zlength (Int × Int)) (((LeftWalkPlan (cursor) (1)) ++ (ForwardSweepPlan (text) (1)))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_split_goal_1 : Prop :=
  forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (n : Int) (k : Int) (rows : (List (List Int))) (p : Int) (t : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (p <= 1)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (k = cursor)) (PreH9 : ((k - 1) <= (n - k))) (PreH10 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text)))) (PreH11 : (1 <= p)) (PreH12 : (p <= k)) (PreH13 : ((0 : Int) <= t)) (PreH14 : (t < (3 * n))) (PreH15 : (((t + (p - 1)) + ((2 * n) - 1)) < (3 * n))) (PreH16 : (t = ((@Zlength (Int × Int)) ((LeftWalkPlan (k) (p)))))) (PreH17 : (SolverOutputBridge (3 * n) (LeftWalkPlan (k) (p)) t out_before rows)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) ,
  (SolverOutputBridge (3 * n) ((LeftWalkPlan (cursor) (1)) ++ (ForwardSweepPlan (text) (1))) t out_before rows)

noncomputable def solver_entail_wit_4_split_goal_2 : Prop :=
  forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (n : Int) (k : Int) (rows : (List (List Int))) (p : Int) (t : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (p <= 1)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (k = cursor)) (PreH9 : ((k - 1) <= (n - k))) (PreH10 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text)))) (PreH11 : (1 <= p)) (PreH12 : (p <= k)) (PreH13 : ((0 : Int) <= t)) (PreH14 : (t < (3 * n))) (PreH15 : (((t + (p - 1)) + ((2 * n) - 1)) < (3 * n))) (PreH16 : (t = ((@Zlength (Int × Int)) ((LeftWalkPlan (k) (p)))))) (PreH17 : (SolverOutputBridge (3 * n) (LeftWalkPlan (k) (p)) t out_before rows)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) ,
  (t = ((@Zlength (Int × Int)) (((LeftWalkPlan (cursor) (1)) ++ (ForwardSweepPlan (text) (1))))))

noncomputable def solver_entail_wit_5 : Prop :=
  (
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (p <= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (k = cursor)) (PreH9 : ((k - 1) <= (n - k))) (PreH10 : (1 <= p)) (PreH11 : (p <= (n + 1))) (PreH12 : ((0 : Int) <= t)) (PreH13 : (t < (3 * n))) (PreH14 : ((p <= n) -> ((t + ((2 * (n - p)) + 1)) < (3 * n)))) (PreH15 : (t = ((@Zlength (Int × Int)) (((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))))))) (PreH16 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text)))) (PreH17 : (SolverOutputBridge (3 * n) ((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))) t out_before rows)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) ,
  (charArray.full s n text)
  ** (charArray2.full out (3 * n) 8 rows)
|--
  EX rows_2 : (List (List Int)),
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (k = cursor) ” &&
  “ ((k - 1) <= (n - k)) ” &&
  “ (1 <= p) ” &&
  “ (p <= n) ” &&
  “ ((0 : Int) <= t) ” &&
  “ (t < (3 * n)) ” &&
  “ ((0 : Int) <= (t + 1)) ” &&
  “ ((t + 1) < (3 * n)) ” &&
  “ ((p < n) -> (((0 : Int) <= (t + 2)) ∧ ((t + 2) < (3 * n)))) ” &&
  “ ((t + ((2 * (n - p)) + 1)) < (3 * n)) ” &&
  “ (t = ((@Zlength (Int × Int)) (((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p)))))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text))) ” &&
  “ (SolverOutputBridge (3 * n) ((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))) t out_before rows_2) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows_2 __default))) = 8)) ” &&
  “ (((@Zlength Int) ((Znth t rows_2 __default))) = 8) ”
  &&  (charArray.full s n text)
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows_2)
  ** (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 (Znth t rows_2 __default))
) ∨
(
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (p <= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (k = cursor)) (PreH9 : ((k - 1) <= (n - k))) (PreH10 : (1 <= p)) (PreH11 : (p <= (n + 1))) (PreH12 : ((0 : Int) <= t)) (PreH13 : (t < (3 * n))) (PreH14 : ((p <= n) -> ((t + ((2 * (n - p)) + 1)) < (3 * n)))) (PreH15 : (t = ((@Zlength (Int × Int)) (((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))))))) (PreH16 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text)))) (PreH17 : (SolverOutputBridge (3 * n) ((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))) t out_before rows)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) ,
  (charArray2.full out (3 * n) 8 rows)
|--
  EX rows_2 : (List (List Int)),
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (k = cursor) ” &&
  “ ((k - 1) <= (n - k)) ” &&
  “ (1 <= p) ” &&
  “ (p <= n) ” &&
  “ ((0 : Int) <= t) ” &&
  “ (t < (3 * n)) ” &&
  “ ((0 : Int) <= (t + 1)) ” &&
  “ ((t + 1) < (3 * n)) ” &&
  “ ((p < n) -> (((0 : Int) <= (t + 2)) ∧ ((t + 2) < (3 * n)))) ” &&
  “ ((t + ((2 * (n - p)) + 1)) < (3 * n)) ” &&
  “ (t = ((@Zlength (Int × Int)) (((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p)))))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text))) ” &&
  “ (SolverOutputBridge (3 * n) ((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))) t out_before rows_2) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows_2 __default))) = 8)) ” &&
  “ (((@Zlength Int) ((Znth t rows_2 __default))) = 8) ”
  &&  (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows_2)
  ** (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 (Znth t rows_2 __default))
)

noncomputable def solver_entail_wit_6 : Prop :=
  (
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) (after : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (p < n)) (PreH2 : (((@Zlength Int) (after)) = 8)) (PreH3 : (ActionSlotBridge (PrintAction ((Znth (p - 1) text (0 : Int)))) (Znth t rows __default) after)) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : (k = cursor)) (PreH11 : ((k - 1) <= (n - k))) (PreH12 : (1 <= p)) (PreH13 : (p <= n)) (PreH14 : ((0 : Int) <= t)) (PreH15 : (t < (3 * n))) (PreH16 : ((0 : Int) <= (t + 1))) (PreH17 : ((t + 1) < (3 * n))) (PreH18 : ((p < n) -> (((0 : Int) <= (t + 2)) ∧ ((t + 2) < (3 * n))))) (PreH19 : ((t + ((2 * (n - p)) + 1)) < (3 * n))) (PreH20 : (t = ((@Zlength (Int × Int)) (((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))))))) (PreH21 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text)))) (PreH22 : (SolverOutputBridge (3 * n) ((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))) t out_before rows)) (PreH23 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH24 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 after)
  ** (charArray.full s n text)
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
|--
  EX rows_2 : (List (List Int)),
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (k = cursor) ” &&
  “ ((k - 1) <= (n - k)) ” &&
  “ (1 <= p) ” &&
  “ (p < n) ” &&
  “ ((0 : Int) <= (t + 1)) ” &&
  “ ((t + 1) < (3 * n)) ” &&
  “ ((0 : Int) <= ((t + 1) + 1)) ” &&
  “ (((t + 1) + 1) < (3 * n)) ” &&
  “ (((t + 1) + (2 * (n - p))) < (3 * n)) ” &&
  “ ((t + 1) = ((@Zlength (Int × Int)) ((((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))) ++ ((PrintAction ((Znth (p - 1) text (0 : Int)))) :: (@List.nil (Int × Int))))))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text))) ” &&
  “ (SolverOutputBridge (3 * n) (((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))) ++ ((PrintAction ((Znth (p - 1) text (0 : Int)))) :: (@List.nil (Int × Int)))) (t + 1) out_before rows_2) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows_2 __default))) = 8)) ” &&
  “ (((@Zlength Int) ((Znth (t + 1) rows_2 __default))) = 8) ”
  &&  (charArray.full s n text)
  ** (charArray2.missing_i out (t + 1) (0 : Int) (3 * n) 8 rows_2)
  ** (charArray.full ((out + ((t + 1) * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 (Znth (t + 1) rows_2 __default))
) ∨
(
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) (after : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (p < n)) (PreH2 : (((@Zlength Int) (after)) = 8)) (PreH3 : (ActionSlotBridge (PrintAction ((Znth (p - 1) text (0 : Int)))) (Znth t rows __default) after)) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : (k = cursor)) (PreH11 : ((k - 1) <= (n - k))) (PreH12 : (1 <= p)) (PreH13 : (p <= n)) (PreH14 : ((0 : Int) <= t)) (PreH15 : (t < (3 * n))) (PreH16 : ((0 : Int) <= (t + 1))) (PreH17 : ((t + 1) < (3 * n))) (PreH18 : ((p < n) -> (((0 : Int) <= (t + 2)) ∧ ((t + 2) < (3 * n))))) (PreH19 : ((t + ((2 * (n - p)) + 1)) < (3 * n))) (PreH20 : (t = ((@Zlength (Int × Int)) (((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))))))) (PreH21 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text)))) (PreH22 : (SolverOutputBridge (3 * n) ((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))) t out_before rows)) (PreH23 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH24 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 after)
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
|--
  EX rows_2 : (List (List Int)),
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (k = cursor) ” &&
  “ ((k - 1) <= (n - k)) ” &&
  “ (1 <= p) ” &&
  “ (p < n) ” &&
  “ ((0 : Int) <= (t + 1)) ” &&
  “ ((t + 1) < (3 * n)) ” &&
  “ ((0 : Int) <= ((t + 1) + 1)) ” &&
  “ (((t + 1) + 1) < (3 * n)) ” &&
  “ (((t + 1) + (2 * (n - p))) < (3 * n)) ” &&
  “ ((t + 1) = ((@Zlength (Int × Int)) ((((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))) ++ ((PrintAction ((Znth (p - 1) text (0 : Int)))) :: (@List.nil (Int × Int))))))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text))) ” &&
  “ (SolverOutputBridge (3 * n) (((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))) ++ ((PrintAction ((Znth (p - 1) text (0 : Int)))) :: (@List.nil (Int × Int)))) (t + 1) out_before rows_2) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows_2 __default))) = 8)) ” &&
  “ (((@Zlength Int) ((Znth (t + 1) rows_2 __default))) = 8) ”
  &&  (charArray2.missing_i out (t + 1) (0 : Int) (3 * n) 8 rows_2)
  ** (charArray.full ((out + ((t + 1) * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 (Znth (t + 1) rows_2 __default))
)

noncomputable def solver_entail_wit_7_1 : Prop :=
  (
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) (after : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength Int) (after)) = 8)) (PreH2 : (ActionSlotBridge RightAction (Znth t rows __default) after)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (k = cursor)) (PreH10 : ((k - 1) <= (n - k))) (PreH11 : (1 <= p)) (PreH12 : (p < n)) (PreH13 : ((0 : Int) <= t)) (PreH14 : (t < (3 * n))) (PreH15 : ((0 : Int) <= (t + 1))) (PreH16 : ((t + 1) < (3 * n))) (PreH17 : ((t + (2 * (n - p))) < (3 * n))) (PreH18 : (t = ((@Zlength (Int × Int)) ((((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))) ++ ((PrintAction ((Znth (p - 1) text (0 : Int)))) :: (@List.nil (Int × Int)))))))) (PreH19 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text)))) (PreH20 : (SolverOutputBridge (3 * n) (((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))) ++ ((PrintAction ((Znth (p - 1) text (0 : Int)))) :: (@List.nil (Int × Int)))) t out_before rows)) (PreH21 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH22 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 after)
  ** (charArray.full s n text)
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
|--
  EX rows_2 : (List (List Int)),
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (k = cursor) ” &&
  “ ((k - 1) <= (n - k)) ” &&
  “ (1 <= (p + 1)) ” &&
  “ ((p + 1) <= (n + 1)) ” &&
  “ ((0 : Int) <= (t + 1)) ” &&
  “ ((t + 1) < (3 * n)) ” &&
  “ (((p + 1) <= n) -> (((t + 1) + ((2 * (n - (p + 1))) + 1)) < (3 * n))) ” &&
  “ ((t + 1) = ((@Zlength (Int × Int)) (((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) ((p + 1))))))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text))) ” &&
  “ (SolverOutputBridge (3 * n) ((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) ((p + 1)))) (t + 1) out_before rows_2) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows_2 __default))) = 8)) ”
  &&  (charArray.full s n text)
  ** (charArray2.full out (3 * n) 8 rows_2)
) ∨
(
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) (after : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength Int) (after)) = 8)) (PreH2 : (ActionSlotBridge RightAction (Znth t rows __default) after)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (k = cursor)) (PreH10 : ((k - 1) <= (n - k))) (PreH11 : (1 <= p)) (PreH12 : (p < n)) (PreH13 : ((0 : Int) <= t)) (PreH14 : (t < (3 * n))) (PreH15 : ((0 : Int) <= (t + 1))) (PreH16 : ((t + 1) < (3 * n))) (PreH17 : ((t + (2 * (n - p))) < (3 * n))) (PreH18 : (t = ((@Zlength (Int × Int)) ((((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))) ++ ((PrintAction ((Znth (p - 1) text (0 : Int)))) :: (@List.nil (Int × Int)))))))) (PreH19 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text)))) (PreH20 : (SolverOutputBridge (3 * n) (((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))) ++ ((PrintAction ((Znth (p - 1) text (0 : Int)))) :: (@List.nil (Int × Int)))) t out_before rows)) (PreH21 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH22 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 after)
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
|--
  EX rows_2 : (List (List Int)),
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (k = cursor) ” &&
  “ ((k - 1) <= (n - k)) ” &&
  “ (1 <= (p + 1)) ” &&
  “ ((p + 1) <= (n + 1)) ” &&
  “ ((0 : Int) <= (t + 1)) ” &&
  “ ((t + 1) < (3 * n)) ” &&
  “ (((p + 1) <= n) -> (((t + 1) + ((2 * (n - (p + 1))) + 1)) < (3 * n))) ” &&
  “ ((t + 1) = ((@Zlength (Int × Int)) (((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) ((p + 1))))))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text))) ” &&
  “ (SolverOutputBridge (3 * n) ((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) ((p + 1)))) (t + 1) out_before rows_2) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows_2 __default))) = 8)) ”
  &&  (charArray2.full out (3 * n) 8 rows_2)
)

noncomputable def solver_entail_wit_7_2 : Prop :=
  (
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) (after : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (p >= n)) (PreH2 : (((@Zlength Int) (after)) = 8)) (PreH3 : (ActionSlotBridge (PrintAction ((Znth (p - 1) text (0 : Int)))) (Znth t rows __default) after)) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : (k = cursor)) (PreH11 : ((k - 1) <= (n - k))) (PreH12 : (1 <= p)) (PreH13 : (p <= n)) (PreH14 : ((0 : Int) <= t)) (PreH15 : (t < (3 * n))) (PreH16 : ((0 : Int) <= (t + 1))) (PreH17 : ((t + 1) < (3 * n))) (PreH18 : ((p < n) -> (((0 : Int) <= (t + 2)) ∧ ((t + 2) < (3 * n))))) (PreH19 : ((t + ((2 * (n - p)) + 1)) < (3 * n))) (PreH20 : (t = ((@Zlength (Int × Int)) (((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))))))) (PreH21 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text)))) (PreH22 : (SolverOutputBridge (3 * n) ((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))) t out_before rows)) (PreH23 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH24 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 after)
  ** (charArray.full s n text)
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
|--
  EX rows_2 : (List (List Int)),
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (k = cursor) ” &&
  “ ((k - 1) <= (n - k)) ” &&
  “ (1 <= (p + 1)) ” &&
  “ ((p + 1) <= (n + 1)) ” &&
  “ ((0 : Int) <= (t + 1)) ” &&
  “ ((t + 1) < (3 * n)) ” &&
  “ (((p + 1) <= n) -> (((t + 1) + ((2 * (n - (p + 1))) + 1)) < (3 * n))) ” &&
  “ ((t + 1) = ((@Zlength (Int × Int)) (((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) ((p + 1))))))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text))) ” &&
  “ (SolverOutputBridge (3 * n) ((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) ((p + 1)))) (t + 1) out_before rows_2) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows_2 __default))) = 8)) ”
  &&  (charArray.full s n text)
  ** (charArray2.full out (3 * n) 8 rows_2)
) ∨
(
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) (after : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (p >= n)) (PreH2 : (((@Zlength Int) (after)) = 8)) (PreH3 : (ActionSlotBridge (PrintAction ((Znth (p - 1) text (0 : Int)))) (Znth t rows __default) after)) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : (k = cursor)) (PreH11 : ((k - 1) <= (n - k))) (PreH12 : (1 <= p)) (PreH13 : (p <= n)) (PreH14 : ((0 : Int) <= t)) (PreH15 : (t < (3 * n))) (PreH16 : ((0 : Int) <= (t + 1))) (PreH17 : ((t + 1) < (3 * n))) (PreH18 : ((p < n) -> (((0 : Int) <= (t + 2)) ∧ ((t + 2) < (3 * n))))) (PreH19 : ((t + ((2 * (n - p)) + 1)) < (3 * n))) (PreH20 : (t = ((@Zlength (Int × Int)) (((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))))))) (PreH21 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text)))) (PreH22 : (SolverOutputBridge (3 * n) ((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))) t out_before rows)) (PreH23 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH24 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 after)
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
|--
  EX rows_2 : (List (List Int)),
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (k = cursor) ” &&
  “ ((k - 1) <= (n - k)) ” &&
  “ (1 <= (p + 1)) ” &&
  “ ((p + 1) <= (n + 1)) ” &&
  “ ((0 : Int) <= (t + 1)) ” &&
  “ ((t + 1) < (3 * n)) ” &&
  “ (((p + 1) <= n) -> (((t + 1) + ((2 * (n - (p + 1))) + 1)) < (3 * n))) ” &&
  “ ((t + 1) = ((@Zlength (Int × Int)) (((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) ((p + 1))))))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text))) ” &&
  “ (SolverOutputBridge (3 * n) ((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) ((p + 1)))) (t + 1) out_before rows_2) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows_2 __default))) = 8)) ”
  &&  (charArray2.full out (3 * n) 8 rows_2)
)

noncomputable def solver_entail_wit_8 : Prop :=
  (
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((k - 1) > (n - k))) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((((((65 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 90)) ∨ ((48 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 57))) ∨ ((Znth i text (0 : Int)) = 46)) ∨ ((Znth i text (0 : Int)) = 33)) ∨ ((Znth i text (0 : Int)) = 44)) ∨ ((Znth i text (0 : Int)) = 63)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (k = cursor)) (PreH9 : (((@Zlength (List Int)) (out_before)) = (3 * n))) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i out_before __default))) = 8))) ,
  (charArray.full s n text)
  ** (charArray2.full out (3 * n) 8 out_before)
|--
  EX rows : (List (List Int)),
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (k = cursor) ” &&
  “ ((k - 1) > (n - k)) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text))) ” &&
  “ (k <= k) ” &&
  “ (k <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) < (3 * n)) ” &&
  “ ((((0 : Int) + (n - k)) + ((2 * n) - 1)) < (3 * n)) ” &&
  “ ((0 : Int) = ((@Zlength (Int × Int)) ((RightWalkPlan (k) (k))))) ” &&
  “ (SolverOutputBridge (3 * n) (RightWalkPlan (k) (k)) (0 : Int) out_before rows) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8)) ”
  &&  (charArray.full s n text)
  ** (charArray2.full out (3 * n) 8 rows)
) ∨
(
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (n : Int) (k : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((k - 1) > (n - k))) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((((((65 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 90)) ∨ ((48 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 57))) ∨ ((Znth i text (0 : Int)) = 46)) ∨ ((Znth i text (0 : Int)) = 33)) ∨ ((Znth i text (0 : Int)) = 44)) ∨ ((Znth i text (0 : Int)) = 63)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (k = cursor)) (PreH9 : (((@Zlength (List Int)) (out_before)) = (3 * n))) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i out_before __default))) = 8))) ,
  TT && emp 
|--
  “ (SolverOutputBridge (3 * n) (RightWalkPlan (cursor) (cursor)) (0 : Int) out_before out_before) ” &&
  “ ((0 : Int) = ((@Zlength (Int × Int)) ((RightWalkPlan (cursor) (cursor))))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  cursor text (RightFirstPlan (cursor) (text))) ”
  &&  emp
)

noncomputable def solver_entail_wit_8_split_goal_1 : Prop :=
  forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (n : Int) (k : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((k - 1) > (n - k))) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((((((65 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 90)) ∨ ((48 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 57))) ∨ ((Znth i text (0 : Int)) = 46)) ∨ ((Znth i text (0 : Int)) = 33)) ∨ ((Znth i text (0 : Int)) = 44)) ∨ ((Znth i text (0 : Int)) = 63)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (k = cursor)) (PreH9 : (((@Zlength (List Int)) (out_before)) = (3 * n))) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i out_before __default))) = 8))) ,
  (SolverOutputBridge (3 * n) (RightWalkPlan (cursor) (cursor)) (0 : Int) out_before out_before)

noncomputable def solver_entail_wit_8_split_goal_2 : Prop :=
  forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (n : Int) (k : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((k - 1) > (n - k))) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((((((65 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 90)) ∨ ((48 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 57))) ∨ ((Znth i text (0 : Int)) = 46)) ∨ ((Znth i text (0 : Int)) = 33)) ∨ ((Znth i text (0 : Int)) = 44)) ∨ ((Znth i text (0 : Int)) = 63)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (k = cursor)) (PreH9 : (((@Zlength (List Int)) (out_before)) = (3 * n))) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i out_before __default))) = 8))) ,
  ((0 : Int) = ((@Zlength (Int × Int)) ((RightWalkPlan (cursor) (cursor)))))

noncomputable def solver_entail_wit_8_split_goal_3 : Prop :=
  forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (n : Int) (k : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((k - 1) > (n - k))) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((((((65 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 90)) ∨ ((48 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 57))) ∨ ((Znth i text (0 : Int)) = 46)) ∨ ((Znth i text (0 : Int)) = 33)) ∨ ((Znth i text (0 : Int)) = 44)) ∨ ((Znth i text (0 : Int)) = 63)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (k = cursor)) (PreH9 : (((@Zlength (List Int)) (out_before)) = (3 * n))) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i out_before __default))) = 8))) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  cursor text (RightFirstPlan (cursor) (text)))

noncomputable def solver_entail_wit_9 : Prop :=
  (
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (p < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (k = cursor)) (PreH9 : ((k - 1) > (n - k))) (PreH10 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text)))) (PreH11 : (k <= p)) (PreH12 : (p <= n)) (PreH13 : ((0 : Int) <= t)) (PreH14 : (t < (3 * n))) (PreH15 : (((t + (n - p)) + ((2 * n) - 1)) < (3 * n))) (PreH16 : (t = ((@Zlength (Int × Int)) ((RightWalkPlan (k) (p)))))) (PreH17 : (SolverOutputBridge (3 * n) (RightWalkPlan (k) (p)) t out_before rows)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) ,
  (charArray.full s n text)
  ** (charArray2.full out (3 * n) 8 rows)
|--
  EX rows_2 : (List (List Int)),
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (k = cursor) ” &&
  “ ((k - 1) > (n - k)) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text))) ” &&
  “ (k <= p) ” &&
  “ (p < n) ” &&
  “ ((0 : Int) <= t) ” &&
  “ (t < (3 * n)) ” &&
  “ ((0 : Int) <= (t + 1)) ” &&
  “ ((t + 1) < (3 * n)) ” &&
  “ (((t + (n - p)) + ((2 * n) - 1)) < (3 * n)) ” &&
  “ (t = ((@Zlength (Int × Int)) ((RightWalkPlan (k) (p))))) ” &&
  “ (SolverOutputBridge (3 * n) (RightWalkPlan (k) (p)) t out_before rows_2) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows_2 __default))) = 8)) ” &&
  “ (((@Zlength Int) ((Znth t rows_2 __default))) = 8) ”
  &&  (charArray.full s n text)
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows_2)
  ** (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 (Znth t rows_2 __default))
) ∨
(
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (p < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (k = cursor)) (PreH9 : ((k - 1) > (n - k))) (PreH10 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text)))) (PreH11 : (k <= p)) (PreH12 : (p <= n)) (PreH13 : ((0 : Int) <= t)) (PreH14 : (t < (3 * n))) (PreH15 : (((t + (n - p)) + ((2 * n) - 1)) < (3 * n))) (PreH16 : (t = ((@Zlength (Int × Int)) ((RightWalkPlan (k) (p)))))) (PreH17 : (SolverOutputBridge (3 * n) (RightWalkPlan (k) (p)) t out_before rows)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) ,
  (charArray2.full out (3 * n) 8 rows)
|--
  EX rows_2 : (List (List Int)),
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (k = cursor) ” &&
  “ ((k - 1) > (n - k)) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text))) ” &&
  “ (k <= p) ” &&
  “ (p < n) ” &&
  “ ((0 : Int) <= t) ” &&
  “ (t < (3 * n)) ” &&
  “ ((0 : Int) <= (t + 1)) ” &&
  “ ((t + 1) < (3 * n)) ” &&
  “ (((t + (n - p)) + ((2 * n) - 1)) < (3 * n)) ” &&
  “ (t = ((@Zlength (Int × Int)) ((RightWalkPlan (k) (p))))) ” &&
  “ (SolverOutputBridge (3 * n) (RightWalkPlan (k) (p)) t out_before rows_2) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows_2 __default))) = 8)) ” &&
  “ (((@Zlength Int) ((Znth t rows_2 __default))) = 8) ”
  &&  (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows_2)
  ** (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 (Znth t rows_2 __default))
)

noncomputable def solver_entail_wit_10 : Prop :=
  (
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) (after : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength Int) (after)) = 8)) (PreH2 : (ActionSlotBridge RightAction (Znth t rows __default) after)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (k = cursor)) (PreH10 : ((k - 1) > (n - k))) (PreH11 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text)))) (PreH12 : (k <= p)) (PreH13 : (p < n)) (PreH14 : ((0 : Int) <= t)) (PreH15 : (t < (3 * n))) (PreH16 : ((0 : Int) <= (t + 1))) (PreH17 : ((t + 1) < (3 * n))) (PreH18 : (((t + (n - p)) + ((2 * n) - 1)) < (3 * n))) (PreH19 : (t = ((@Zlength (Int × Int)) ((RightWalkPlan (k) (p)))))) (PreH20 : (SolverOutputBridge (3 * n) (RightWalkPlan (k) (p)) t out_before rows)) (PreH21 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH22 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 after)
  ** (charArray.full s n text)
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
|--
  EX rows_2 : (List (List Int)),
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (k = cursor) ” &&
  “ ((k - 1) > (n - k)) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text))) ” &&
  “ (k <= (p + 1)) ” &&
  “ ((p + 1) <= n) ” &&
  “ ((0 : Int) <= (t + 1)) ” &&
  “ ((t + 1) < (3 * n)) ” &&
  “ ((((t + 1) + (n - (p + 1))) + ((2 * n) - 1)) < (3 * n)) ” &&
  “ ((t + 1) = ((@Zlength (Int × Int)) ((RightWalkPlan (k) ((p + 1)))))) ” &&
  “ (SolverOutputBridge (3 * n) (RightWalkPlan (k) ((p + 1))) (t + 1) out_before rows_2) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows_2 __default))) = 8)) ”
  &&  (charArray.full s n text)
  ** (charArray2.full out (3 * n) 8 rows_2)
) ∨
(
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) (after : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength Int) (after)) = 8)) (PreH2 : (ActionSlotBridge RightAction (Znth t rows __default) after)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (k = cursor)) (PreH10 : ((k - 1) > (n - k))) (PreH11 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text)))) (PreH12 : (k <= p)) (PreH13 : (p < n)) (PreH14 : ((0 : Int) <= t)) (PreH15 : (t < (3 * n))) (PreH16 : ((0 : Int) <= (t + 1))) (PreH17 : ((t + 1) < (3 * n))) (PreH18 : (((t + (n - p)) + ((2 * n) - 1)) < (3 * n))) (PreH19 : (t = ((@Zlength (Int × Int)) ((RightWalkPlan (k) (p)))))) (PreH20 : (SolverOutputBridge (3 * n) (RightWalkPlan (k) (p)) t out_before rows)) (PreH21 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH22 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 after)
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
|--
  EX rows_2 : (List (List Int)),
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (k = cursor) ” &&
  “ ((k - 1) > (n - k)) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text))) ” &&
  “ (k <= (p + 1)) ” &&
  “ ((p + 1) <= n) ” &&
  “ ((0 : Int) <= (t + 1)) ” &&
  “ ((t + 1) < (3 * n)) ” &&
  “ ((((t + 1) + (n - (p + 1))) + ((2 * n) - 1)) < (3 * n)) ” &&
  “ ((t + 1) = ((@Zlength (Int × Int)) ((RightWalkPlan (k) ((p + 1)))))) ” &&
  “ (SolverOutputBridge (3 * n) (RightWalkPlan (k) ((p + 1))) (t + 1) out_before rows_2) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows_2 __default))) = 8)) ”
  &&  (charArray2.full out (3 * n) 8 rows_2)
)

noncomputable def solver_entail_wit_11 : Prop :=
  (
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (p >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (k = cursor)) (PreH9 : ((k - 1) > (n - k))) (PreH10 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text)))) (PreH11 : (k <= p)) (PreH12 : (p <= n)) (PreH13 : ((0 : Int) <= t)) (PreH14 : (t < (3 * n))) (PreH15 : (((t + (n - p)) + ((2 * n) - 1)) < (3 * n))) (PreH16 : (t = ((@Zlength (Int × Int)) ((RightWalkPlan (k) (p)))))) (PreH17 : (SolverOutputBridge (3 * n) (RightWalkPlan (k) (p)) t out_before rows)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) ,
  (charArray.full s n text)
  ** (charArray2.full out (3 * n) 8 rows)
|--
  EX rows_2 : (List (List Int)),
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (k = cursor) ” &&
  “ ((k - 1) > (n - k)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= n) ” &&
  “ ((0 : Int) <= t) ” &&
  “ (t < (3 * n)) ” &&
  “ ((n > (0 : Int)) -> ((t + ((2 * n) - 1)) < (3 * n))) ” &&
  “ (t = ((@Zlength (Int × Int)) (((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (n)))))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text))) ” &&
  “ (SolverOutputBridge (3 * n) ((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (n))) t out_before rows_2) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows_2 __default))) = 8)) ”
  &&  (charArray.full s n text)
  ** (charArray2.full out (3 * n) 8 rows_2)
) ∨
(
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (n : Int) (k : Int) (rows : (List (List Int))) (p : Int) (t : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (p >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (k = cursor)) (PreH9 : ((k - 1) > (n - k))) (PreH10 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text)))) (PreH11 : (k <= p)) (PreH12 : (p <= n)) (PreH13 : ((0 : Int) <= t)) (PreH14 : (t < (3 * n))) (PreH15 : (((t + (n - p)) + ((2 * n) - 1)) < (3 * n))) (PreH16 : (t = ((@Zlength (Int × Int)) ((RightWalkPlan (k) (p)))))) (PreH17 : (SolverOutputBridge (3 * n) (RightWalkPlan (k) (p)) t out_before rows)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) ,
  TT && emp 
|--
  “ (SolverOutputBridge (3 * n) ((RightWalkPlan (cursor) (n)) ++ (BackwardSweepPlan (text) (n))) t out_before rows) ” &&
  “ (t = ((@Zlength (Int × Int)) (((RightWalkPlan (cursor) (n)) ++ (BackwardSweepPlan (text) (n)))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_11_split_goal_1 : Prop :=
  forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (n : Int) (k : Int) (rows : (List (List Int))) (p : Int) (t : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (p >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (k = cursor)) (PreH9 : ((k - 1) > (n - k))) (PreH10 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text)))) (PreH11 : (k <= p)) (PreH12 : (p <= n)) (PreH13 : ((0 : Int) <= t)) (PreH14 : (t < (3 * n))) (PreH15 : (((t + (n - p)) + ((2 * n) - 1)) < (3 * n))) (PreH16 : (t = ((@Zlength (Int × Int)) ((RightWalkPlan (k) (p)))))) (PreH17 : (SolverOutputBridge (3 * n) (RightWalkPlan (k) (p)) t out_before rows)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) ,
  (SolverOutputBridge (3 * n) ((RightWalkPlan (cursor) (n)) ++ (BackwardSweepPlan (text) (n))) t out_before rows)

noncomputable def solver_entail_wit_11_split_goal_2 : Prop :=
  forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (n : Int) (k : Int) (rows : (List (List Int))) (p : Int) (t : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (p >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (k = cursor)) (PreH9 : ((k - 1) > (n - k))) (PreH10 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text)))) (PreH11 : (k <= p)) (PreH12 : (p <= n)) (PreH13 : ((0 : Int) <= t)) (PreH14 : (t < (3 * n))) (PreH15 : (((t + (n - p)) + ((2 * n) - 1)) < (3 * n))) (PreH16 : (t = ((@Zlength (Int × Int)) ((RightWalkPlan (k) (p)))))) (PreH17 : (SolverOutputBridge (3 * n) (RightWalkPlan (k) (p)) t out_before rows)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) ,
  (t = ((@Zlength (Int × Int)) (((RightWalkPlan (cursor) (n)) ++ (BackwardSweepPlan (text) (n))))))

noncomputable def solver_entail_wit_12 : Prop :=
  (
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (p >= 1)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (k = cursor)) (PreH9 : ((k - 1) > (n - k))) (PreH10 : ((0 : Int) <= p)) (PreH11 : (p <= n)) (PreH12 : ((0 : Int) <= t)) (PreH13 : (t < (3 * n))) (PreH14 : ((p > (0 : Int)) -> ((t + ((2 * p) - 1)) < (3 * n)))) (PreH15 : (t = ((@Zlength (Int × Int)) (((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))))))) (PreH16 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text)))) (PreH17 : (SolverOutputBridge (3 * n) ((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))) t out_before rows)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) ,
  (charArray.full s n text)
  ** (charArray2.full out (3 * n) 8 rows)
|--
  EX rows_2 : (List (List Int)),
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (k = cursor) ” &&
  “ ((k - 1) > (n - k)) ” &&
  “ (1 <= p) ” &&
  “ (p <= n) ” &&
  “ ((0 : Int) <= t) ” &&
  “ (t < (3 * n)) ” &&
  “ ((0 : Int) <= (t + 1)) ” &&
  “ ((t + 1) < (3 * n)) ” &&
  “ ((p > 1) -> (((0 : Int) <= (t + 2)) ∧ ((t + 2) < (3 * n)))) ” &&
  “ ((t + ((2 * p) - 1)) < (3 * n)) ” &&
  “ (t = ((@Zlength (Int × Int)) (((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p)))))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text))) ” &&
  “ (SolverOutputBridge (3 * n) ((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))) t out_before rows_2) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows_2 __default))) = 8)) ” &&
  “ (((@Zlength Int) ((Znth t rows_2 __default))) = 8) ”
  &&  (charArray.full s n text)
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows_2)
  ** (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 (Znth t rows_2 __default))
) ∨
(
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (p >= 1)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (k = cursor)) (PreH9 : ((k - 1) > (n - k))) (PreH10 : ((0 : Int) <= p)) (PreH11 : (p <= n)) (PreH12 : ((0 : Int) <= t)) (PreH13 : (t < (3 * n))) (PreH14 : ((p > (0 : Int)) -> ((t + ((2 * p) - 1)) < (3 * n)))) (PreH15 : (t = ((@Zlength (Int × Int)) (((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))))))) (PreH16 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text)))) (PreH17 : (SolverOutputBridge (3 * n) ((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))) t out_before rows)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) ,
  (charArray2.full out (3 * n) 8 rows)
|--
  EX rows_2 : (List (List Int)),
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (k = cursor) ” &&
  “ ((k - 1) > (n - k)) ” &&
  “ (1 <= p) ” &&
  “ (p <= n) ” &&
  “ ((0 : Int) <= t) ” &&
  “ (t < (3 * n)) ” &&
  “ ((0 : Int) <= (t + 1)) ” &&
  “ ((t + 1) < (3 * n)) ” &&
  “ ((p > 1) -> (((0 : Int) <= (t + 2)) ∧ ((t + 2) < (3 * n)))) ” &&
  “ ((t + ((2 * p) - 1)) < (3 * n)) ” &&
  “ (t = ((@Zlength (Int × Int)) (((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p)))))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text))) ” &&
  “ (SolverOutputBridge (3 * n) ((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))) t out_before rows_2) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows_2 __default))) = 8)) ” &&
  “ (((@Zlength Int) ((Znth t rows_2 __default))) = 8) ”
  &&  (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows_2)
  ** (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 (Znth t rows_2 __default))
)

noncomputable def solver_entail_wit_13 : Prop :=
  (
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) (after : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (p > 1)) (PreH2 : (((@Zlength Int) (after)) = 8)) (PreH3 : (ActionSlotBridge (PrintAction ((Znth (p - 1) text (0 : Int)))) (Znth t rows __default) after)) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : (k = cursor)) (PreH11 : ((k - 1) > (n - k))) (PreH12 : (1 <= p)) (PreH13 : (p <= n)) (PreH14 : ((0 : Int) <= t)) (PreH15 : (t < (3 * n))) (PreH16 : ((0 : Int) <= (t + 1))) (PreH17 : ((t + 1) < (3 * n))) (PreH18 : ((p > 1) -> (((0 : Int) <= (t + 2)) ∧ ((t + 2) < (3 * n))))) (PreH19 : ((t + ((2 * p) - 1)) < (3 * n))) (PreH20 : (t = ((@Zlength (Int × Int)) (((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))))))) (PreH21 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text)))) (PreH22 : (SolverOutputBridge (3 * n) ((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))) t out_before rows)) (PreH23 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH24 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 after)
  ** (charArray.full s n text)
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
|--
  EX rows_2 : (List (List Int)),
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (k = cursor) ” &&
  “ ((k - 1) > (n - k)) ” &&
  “ (1 < p) ” &&
  “ (p <= n) ” &&
  “ ((0 : Int) <= (t + 1)) ” &&
  “ ((t + 1) < (3 * n)) ” &&
  “ ((0 : Int) <= ((t + 1) + 1)) ” &&
  “ (((t + 1) + 1) < (3 * n)) ” &&
  “ (((t + 1) + (2 * (p - 1))) < (3 * n)) ” &&
  “ ((t + 1) = ((@Zlength (Int × Int)) ((((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))) ++ ((PrintAction ((Znth (p - 1) text (0 : Int)))) :: (@List.nil (Int × Int))))))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text))) ” &&
  “ (SolverOutputBridge (3 * n) (((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))) ++ ((PrintAction ((Znth (p - 1) text (0 : Int)))) :: (@List.nil (Int × Int)))) (t + 1) out_before rows_2) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows_2 __default))) = 8)) ” &&
  “ (((@Zlength Int) ((Znth (t + 1) rows_2 __default))) = 8) ”
  &&  (charArray.full s n text)
  ** (charArray2.missing_i out (t + 1) (0 : Int) (3 * n) 8 rows_2)
  ** (charArray.full ((out + ((t + 1) * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 (Znth (t + 1) rows_2 __default))
) ∨
(
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) (after : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (p > 1)) (PreH2 : (((@Zlength Int) (after)) = 8)) (PreH3 : (ActionSlotBridge (PrintAction ((Znth (p - 1) text (0 : Int)))) (Znth t rows __default) after)) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : (k = cursor)) (PreH11 : ((k - 1) > (n - k))) (PreH12 : (1 <= p)) (PreH13 : (p <= n)) (PreH14 : ((0 : Int) <= t)) (PreH15 : (t < (3 * n))) (PreH16 : ((0 : Int) <= (t + 1))) (PreH17 : ((t + 1) < (3 * n))) (PreH18 : ((p > 1) -> (((0 : Int) <= (t + 2)) ∧ ((t + 2) < (3 * n))))) (PreH19 : ((t + ((2 * p) - 1)) < (3 * n))) (PreH20 : (t = ((@Zlength (Int × Int)) (((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))))))) (PreH21 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text)))) (PreH22 : (SolverOutputBridge (3 * n) ((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))) t out_before rows)) (PreH23 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH24 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 after)
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
|--
  EX rows_2 : (List (List Int)),
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (k = cursor) ” &&
  “ ((k - 1) > (n - k)) ” &&
  “ (1 < p) ” &&
  “ (p <= n) ” &&
  “ ((0 : Int) <= (t + 1)) ” &&
  “ ((t + 1) < (3 * n)) ” &&
  “ ((0 : Int) <= ((t + 1) + 1)) ” &&
  “ (((t + 1) + 1) < (3 * n)) ” &&
  “ (((t + 1) + (2 * (p - 1))) < (3 * n)) ” &&
  “ ((t + 1) = ((@Zlength (Int × Int)) ((((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))) ++ ((PrintAction ((Znth (p - 1) text (0 : Int)))) :: (@List.nil (Int × Int))))))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text))) ” &&
  “ (SolverOutputBridge (3 * n) (((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))) ++ ((PrintAction ((Znth (p - 1) text (0 : Int)))) :: (@List.nil (Int × Int)))) (t + 1) out_before rows_2) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows_2 __default))) = 8)) ” &&
  “ (((@Zlength Int) ((Znth (t + 1) rows_2 __default))) = 8) ”
  &&  (charArray2.missing_i out (t + 1) (0 : Int) (3 * n) 8 rows_2)
  ** (charArray.full ((out + ((t + 1) * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 (Znth (t + 1) rows_2 __default))
)

noncomputable def solver_entail_wit_14_1 : Prop :=
  (
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) (after : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength Int) (after)) = 8)) (PreH2 : (ActionSlotBridge LeftAction (Znth t rows __default) after)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (k = cursor)) (PreH10 : ((k - 1) > (n - k))) (PreH11 : (1 < p)) (PreH12 : (p <= n)) (PreH13 : ((0 : Int) <= t)) (PreH14 : (t < (3 * n))) (PreH15 : ((0 : Int) <= (t + 1))) (PreH16 : ((t + 1) < (3 * n))) (PreH17 : ((t + (2 * (p - 1))) < (3 * n))) (PreH18 : (t = ((@Zlength (Int × Int)) ((((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))) ++ ((PrintAction ((Znth (p - 1) text (0 : Int)))) :: (@List.nil (Int × Int)))))))) (PreH19 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text)))) (PreH20 : (SolverOutputBridge (3 * n) (((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))) ++ ((PrintAction ((Znth (p - 1) text (0 : Int)))) :: (@List.nil (Int × Int)))) t out_before rows)) (PreH21 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH22 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 after)
  ** (charArray.full s n text)
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
|--
  EX rows_2 : (List (List Int)),
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (k = cursor) ” &&
  “ ((k - 1) > (n - k)) ” &&
  “ ((0 : Int) <= (p - 1)) ” &&
  “ ((p - 1) <= n) ” &&
  “ ((0 : Int) <= (t + 1)) ” &&
  “ ((t + 1) < (3 * n)) ” &&
  “ (((p - 1) > (0 : Int)) -> (((t + 1) + ((2 * (p - 1)) - 1)) < (3 * n))) ” &&
  “ ((t + 1) = ((@Zlength (Int × Int)) (((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) ((p - 1))))))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text))) ” &&
  “ (SolverOutputBridge (3 * n) ((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) ((p - 1)))) (t + 1) out_before rows_2) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows_2 __default))) = 8)) ”
  &&  (charArray.full s n text)
  ** (charArray2.full out (3 * n) 8 rows_2)
) ∨
(
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) (after : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength Int) (after)) = 8)) (PreH2 : (ActionSlotBridge LeftAction (Znth t rows __default) after)) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH8 : (n = ((@Zlength Int) (text)))) (PreH9 : (k = cursor)) (PreH10 : ((k - 1) > (n - k))) (PreH11 : (1 < p)) (PreH12 : (p <= n)) (PreH13 : ((0 : Int) <= t)) (PreH14 : (t < (3 * n))) (PreH15 : ((0 : Int) <= (t + 1))) (PreH16 : ((t + 1) < (3 * n))) (PreH17 : ((t + (2 * (p - 1))) < (3 * n))) (PreH18 : (t = ((@Zlength (Int × Int)) ((((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))) ++ ((PrintAction ((Znth (p - 1) text (0 : Int)))) :: (@List.nil (Int × Int)))))))) (PreH19 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text)))) (PreH20 : (SolverOutputBridge (3 * n) (((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))) ++ ((PrintAction ((Znth (p - 1) text (0 : Int)))) :: (@List.nil (Int × Int)))) t out_before rows)) (PreH21 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH22 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 after)
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
|--
  EX rows_2 : (List (List Int)),
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (k = cursor) ” &&
  “ ((k - 1) > (n - k)) ” &&
  “ ((0 : Int) <= (p - 1)) ” &&
  “ ((p - 1) <= n) ” &&
  “ ((0 : Int) <= (t + 1)) ” &&
  “ ((t + 1) < (3 * n)) ” &&
  “ (((p - 1) > (0 : Int)) -> (((t + 1) + ((2 * (p - 1)) - 1)) < (3 * n))) ” &&
  “ ((t + 1) = ((@Zlength (Int × Int)) (((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) ((p - 1))))))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text))) ” &&
  “ (SolverOutputBridge (3 * n) ((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) ((p - 1)))) (t + 1) out_before rows_2) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows_2 __default))) = 8)) ”
  &&  (charArray2.full out (3 * n) 8 rows_2)
)

noncomputable def solver_entail_wit_14_2 : Prop :=
  (
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) (after : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (p <= 1)) (PreH2 : (((@Zlength Int) (after)) = 8)) (PreH3 : (ActionSlotBridge (PrintAction ((Znth (p - 1) text (0 : Int)))) (Znth t rows __default) after)) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : (k = cursor)) (PreH11 : ((k - 1) > (n - k))) (PreH12 : (1 <= p)) (PreH13 : (p <= n)) (PreH14 : ((0 : Int) <= t)) (PreH15 : (t < (3 * n))) (PreH16 : ((0 : Int) <= (t + 1))) (PreH17 : ((t + 1) < (3 * n))) (PreH18 : ((p > 1) -> (((0 : Int) <= (t + 2)) ∧ ((t + 2) < (3 * n))))) (PreH19 : ((t + ((2 * p) - 1)) < (3 * n))) (PreH20 : (t = ((@Zlength (Int × Int)) (((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))))))) (PreH21 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text)))) (PreH22 : (SolverOutputBridge (3 * n) ((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))) t out_before rows)) (PreH23 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH24 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 after)
  ** (charArray.full s n text)
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
|--
  EX rows_2 : (List (List Int)),
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (k = cursor) ” &&
  “ ((k - 1) > (n - k)) ” &&
  “ ((0 : Int) <= (p - 1)) ” &&
  “ ((p - 1) <= n) ” &&
  “ ((0 : Int) <= (t + 1)) ” &&
  “ ((t + 1) < (3 * n)) ” &&
  “ (((p - 1) > (0 : Int)) -> (((t + 1) + ((2 * (p - 1)) - 1)) < (3 * n))) ” &&
  “ ((t + 1) = ((@Zlength (Int × Int)) (((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) ((p - 1))))))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text))) ” &&
  “ (SolverOutputBridge (3 * n) ((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) ((p - 1)))) (t + 1) out_before rows_2) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows_2 __default))) = 8)) ”
  &&  (charArray.full s n text)
  ** (charArray2.full out (3 * n) 8 rows_2)
) ∨
(
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) (after : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (p <= 1)) (PreH2 : (((@Zlength Int) (after)) = 8)) (PreH3 : (ActionSlotBridge (PrintAction ((Znth (p - 1) text (0 : Int)))) (Znth t rows __default) after)) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : (k = cursor)) (PreH11 : ((k - 1) > (n - k))) (PreH12 : (1 <= p)) (PreH13 : (p <= n)) (PreH14 : ((0 : Int) <= t)) (PreH15 : (t < (3 * n))) (PreH16 : ((0 : Int) <= (t + 1))) (PreH17 : ((t + 1) < (3 * n))) (PreH18 : ((p > 1) -> (((0 : Int) <= (t + 2)) ∧ ((t + 2) < (3 * n))))) (PreH19 : ((t + ((2 * p) - 1)) < (3 * n))) (PreH20 : (t = ((@Zlength (Int × Int)) (((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))))))) (PreH21 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text)))) (PreH22 : (SolverOutputBridge (3 * n) ((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))) t out_before rows)) (PreH23 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH24 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 after)
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
|--
  EX rows_2 : (List (List Int)),
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (k = cursor) ” &&
  “ ((k - 1) > (n - k)) ” &&
  “ ((0 : Int) <= (p - 1)) ” &&
  “ ((p - 1) <= n) ” &&
  “ ((0 : Int) <= (t + 1)) ” &&
  “ ((t + 1) < (3 * n)) ” &&
  “ (((p - 1) > (0 : Int)) -> (((t + 1) + ((2 * (p - 1)) - 1)) < (3 * n))) ” &&
  “ ((t + 1) = ((@Zlength (Int × Int)) (((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) ((p - 1))))))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text))) ” &&
  “ (SolverOutputBridge (3 * n) ((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) ((p - 1)))) (t + 1) out_before rows_2) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows_2 __default))) = 8)) ”
  &&  (charArray2.full out (3 * n) 8 rows_2)
)

noncomputable def solver_return_wit_1 : Prop :=
  (
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (p > n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (k = cursor)) (PreH9 : ((k - 1) <= (n - k))) (PreH10 : (1 <= p)) (PreH11 : (p <= (n + 1))) (PreH12 : ((0 : Int) <= t)) (PreH13 : (t < (3 * n))) (PreH14 : ((p <= n) -> ((t + ((2 * (n - p)) + 1)) < (3 * n)))) (PreH15 : (t = ((@Zlength (Int × Int)) (((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))))))) (PreH16 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text)))) (PreH17 : (SolverOutputBridge (3 * n) ((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))) t out_before rows)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) ,
  (charArray.full s n text)
  ** (charArray2.full out (3 * n) 8 rows)
|--
  EX out_spec : (List (Int × Int)), EX out_after : (List (List Int)),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  cursor text out_spec) ” &&
  “ (SolverOutputBridge (3 * n) out_spec t out_before out_after) ”
  &&  (charArray.full s n text)
  ** (charArray2.full out (3 * n) 8 out_after)
) ∨
(
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (n : Int) (k : Int) (rows : (List (List Int))) (p : Int) (t : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (p > n)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (k = cursor)) (PreH9 : ((k - 1) <= (n - k))) (PreH10 : (1 <= p)) (PreH11 : (p <= (n + 1))) (PreH12 : ((0 : Int) <= t)) (PreH13 : (t < (3 * n))) (PreH14 : ((p <= n) -> ((t + ((2 * (n - p)) + 1)) < (3 * n)))) (PreH15 : (t = ((@Zlength (Int × Int)) (((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))))))) (PreH16 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text)))) (PreH17 : (SolverOutputBridge (3 * n) ((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))) t out_before rows)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) ,
  TT && emp 
|--
  EX out_spec : (List (Int × Int)),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  cursor text out_spec) ” &&
  “ (SolverOutputBridge (3 * ((@Zlength Int) (text))) out_spec ((@Zlength (Int × Int)) (((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))))) out_before rows) ”
  &&  emp
)

noncomputable def solver_return_wit_2 : Prop :=
  (
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (p < 1)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (k = cursor)) (PreH9 : ((k - 1) > (n - k))) (PreH10 : ((0 : Int) <= p)) (PreH11 : (p <= n)) (PreH12 : ((0 : Int) <= t)) (PreH13 : (t < (3 * n))) (PreH14 : ((p > (0 : Int)) -> ((t + ((2 * p) - 1)) < (3 * n)))) (PreH15 : (t = ((@Zlength (Int × Int)) (((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))))))) (PreH16 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text)))) (PreH17 : (SolverOutputBridge (3 * n) ((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))) t out_before rows)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) ,
  (charArray.full s n text)
  ** (charArray2.full out (3 * n) 8 rows)
|--
  EX out_spec : (List (Int × Int)), EX out_after : (List (List Int)),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  cursor text out_spec) ” &&
  “ (SolverOutputBridge (3 * n) out_spec t out_before out_after) ”
  &&  (charArray.full s n text)
  ** (charArray2.full out (3 * n) 8 out_after)
) ∨
(
forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (n : Int) (k : Int) (rows : (List (List Int))) (p : Int) (t : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (p < 1)) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : (k = cursor)) (PreH9 : ((k - 1) > (n - k))) (PreH10 : ((0 : Int) <= p)) (PreH11 : (p <= n)) (PreH12 : ((0 : Int) <= t)) (PreH13 : (t < (3 * n))) (PreH14 : ((p > (0 : Int)) -> ((t + ((2 * p) - 1)) < (3 * n)))) (PreH15 : (t = ((@Zlength (Int × Int)) (((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))))))) (PreH16 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text)))) (PreH17 : (SolverOutputBridge (3 * n) ((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))) t out_before rows)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) ,
  TT && emp 
|--
  EX out_spec : (List (Int × Int)),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  cursor text out_spec) ” &&
  “ (SolverOutputBridge (3 * ((@Zlength Int) (text))) out_spec ((@Zlength (Int × Int)) (((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))))) out_before rows) ”
  &&  emp
)

noncomputable def solver_partial_solve_wit_1 : Prop :=
  forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH6 : (n = ((@Zlength Int) (text)))) (PreH7 : (k = cursor)) (PreH8 : ((k - 1) <= (n - k))) (PreH9 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text)))) (PreH10 : (1 < p)) (PreH11 : (p <= k)) (PreH12 : ((0 : Int) <= t)) (PreH13 : (t < (3 * n))) (PreH14 : ((0 : Int) <= (t + 1))) (PreH15 : ((t + 1) < (3 * n))) (PreH16 : (((t + (p - 1)) + ((2 * n) - 1)) < (3 * n))) (PreH17 : (t = ((@Zlength (Int × Int)) ((LeftWalkPlan (k) (p)))))) (PreH18 : (SolverOutputBridge (3 * n) (LeftWalkPlan (k) (p)) t out_before rows)) (PreH19 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH20 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  (charArray.full s n text)
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
  ** (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 (Znth t rows __default))
|--
  “ (((@Zlength Int) ((Znth t rows __default))) = 8) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (k = cursor) ” &&
  “ ((k - 1) <= (n - k)) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text))) ” &&
  “ (1 < p) ” &&
  “ (p <= k) ” &&
  “ ((0 : Int) <= t) ” &&
  “ (t < (3 * n)) ” &&
  “ ((0 : Int) <= (t + 1)) ” &&
  “ ((t + 1) < (3 * n)) ” &&
  “ (((t + (p - 1)) + ((2 * n) - 1)) < (3 * n)) ” &&
  “ (t = ((@Zlength (Int × Int)) ((LeftWalkPlan (k) (p))))) ” &&
  “ (SolverOutputBridge (3 * n) (LeftWalkPlan (k) (p)) t out_before rows) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8)) ” &&
  “ (((@Zlength Int) ((Znth t rows __default))) = 8) ”
  &&  (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 (Znth t rows __default))
  ** (charArray.full s n text)
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows)

noncomputable def solver_partial_solve_wit_2 : Prop :=
  forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH6 : (n = ((@Zlength Int) (text)))) (PreH7 : (k = cursor)) (PreH8 : ((k - 1) <= (n - k))) (PreH9 : (1 <= p)) (PreH10 : (p <= n)) (PreH11 : ((0 : Int) <= t)) (PreH12 : (t < (3 * n))) (PreH13 : ((0 : Int) <= (t + 1))) (PreH14 : ((t + 1) < (3 * n))) (PreH15 : ((p < n) -> (((0 : Int) <= (t + 2)) ∧ ((t + 2) < (3 * n))))) (PreH16 : ((t + ((2 * (n - p)) + 1)) < (3 * n))) (PreH17 : (t = ((@Zlength (Int × Int)) (((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))))))) (PreH18 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text)))) (PreH19 : (SolverOutputBridge (3 * n) ((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))) t out_before rows)) (PreH20 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH21 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  (charArray.full s n text)
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
  ** (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 (Znth t rows __default))
|--
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (k = cursor) ” &&
  “ ((k - 1) <= (n - k)) ” &&
  “ (1 <= p) ” &&
  “ (p <= n) ” &&
  “ ((0 : Int) <= t) ” &&
  “ (t < (3 * n)) ” &&
  “ ((0 : Int) <= (t + 1)) ” &&
  “ ((t + 1) < (3 * n)) ” &&
  “ ((p < n) -> (((0 : Int) <= (t + 2)) ∧ ((t + 2) < (3 * n)))) ” &&
  “ ((t + ((2 * (n - p)) + 1)) < (3 * n)) ” &&
  “ (t = ((@Zlength (Int × Int)) (((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p)))))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text))) ” &&
  “ (SolverOutputBridge (3 * n) ((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))) t out_before rows) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8)) ” &&
  “ (((@Zlength Int) ((Znth t rows __default))) = 8) ”
  &&  (((s + ((p - 1) * sizeof(CHAR)))) # Char |-> ((Znth (p - 1) text (0 : Int))))
  ** (charArray.missing_i s (p - 1) (0 : Int) n text)
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
  ** (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 (Znth t rows __default))

noncomputable def solver_partial_solve_wit_3 : Prop :=
  forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH6 : (n = ((@Zlength Int) (text)))) (PreH7 : (k = cursor)) (PreH8 : ((k - 1) <= (n - k))) (PreH9 : (1 <= p)) (PreH10 : (p <= n)) (PreH11 : ((0 : Int) <= t)) (PreH12 : (t < (3 * n))) (PreH13 : ((0 : Int) <= (t + 1))) (PreH14 : ((t + 1) < (3 * n))) (PreH15 : ((p < n) -> (((0 : Int) <= (t + 2)) ∧ ((t + 2) < (3 * n))))) (PreH16 : ((t + ((2 * (n - p)) + 1)) < (3 * n))) (PreH17 : (t = ((@Zlength (Int × Int)) (((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))))))) (PreH18 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text)))) (PreH19 : (SolverOutputBridge (3 * n) ((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))) t out_before rows)) (PreH20 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH21 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  (charArray.full s n text)
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
  ** (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 (Znth t rows __default))
|--
  “ (((@Zlength Int) ((Znth t rows __default))) = 8) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (k = cursor) ” &&
  “ ((k - 1) <= (n - k)) ” &&
  “ (1 <= p) ” &&
  “ (p <= n) ” &&
  “ ((0 : Int) <= t) ” &&
  “ (t < (3 * n)) ” &&
  “ ((0 : Int) <= (t + 1)) ” &&
  “ ((t + 1) < (3 * n)) ” &&
  “ ((p < n) -> (((0 : Int) <= (t + 2)) ∧ ((t + 2) < (3 * n)))) ” &&
  “ ((t + ((2 * (n - p)) + 1)) < (3 * n)) ” &&
  “ (t = ((@Zlength (Int × Int)) (((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p)))))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text))) ” &&
  “ (SolverOutputBridge (3 * n) ((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))) t out_before rows) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8)) ” &&
  “ (((@Zlength Int) ((Znth t rows __default))) = 8) ”
  &&  (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 (Znth t rows __default))
  ** (charArray.full s n text)
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows)

noncomputable def solver_partial_solve_wit_4 : Prop :=
  forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH6 : (n = ((@Zlength Int) (text)))) (PreH7 : (k = cursor)) (PreH8 : ((k - 1) <= (n - k))) (PreH9 : (1 <= p)) (PreH10 : (p < n)) (PreH11 : ((0 : Int) <= t)) (PreH12 : (t < (3 * n))) (PreH13 : ((0 : Int) <= (t + 1))) (PreH14 : ((t + 1) < (3 * n))) (PreH15 : ((t + (2 * (n - p))) < (3 * n))) (PreH16 : (t = ((@Zlength (Int × Int)) ((((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))) ++ ((PrintAction ((Znth (p - 1) text (0 : Int)))) :: (@List.nil (Int × Int)))))))) (PreH17 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text)))) (PreH18 : (SolverOutputBridge (3 * n) (((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))) ++ ((PrintAction ((Znth (p - 1) text (0 : Int)))) :: (@List.nil (Int × Int)))) t out_before rows)) (PreH19 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH20 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  (charArray.full s n text)
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
  ** (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 (Znth t rows __default))
|--
  “ (((@Zlength Int) ((Znth t rows __default))) = 8) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (k = cursor) ” &&
  “ ((k - 1) <= (n - k)) ” &&
  “ (1 <= p) ” &&
  “ (p < n) ” &&
  “ ((0 : Int) <= t) ” &&
  “ (t < (3 * n)) ” &&
  “ ((0 : Int) <= (t + 1)) ” &&
  “ ((t + 1) < (3 * n)) ” &&
  “ ((t + (2 * (n - p))) < (3 * n)) ” &&
  “ (t = ((@Zlength (Int × Int)) ((((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))) ++ ((PrintAction ((Znth (p - 1) text (0 : Int)))) :: (@List.nil (Int × Int))))))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (LeftFirstPlan (k) (text))) ” &&
  “ (SolverOutputBridge (3 * n) (((LeftWalkPlan (k) (1)) ++ (ForwardSweepPlan (text) (p))) ++ ((PrintAction ((Znth (p - 1) text (0 : Int)))) :: (@List.nil (Int × Int)))) t out_before rows) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8)) ” &&
  “ (((@Zlength Int) ((Znth t rows __default))) = 8) ”
  &&  (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 (Znth t rows __default))
  ** (charArray.full s n text)
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows)

noncomputable def solver_partial_solve_wit_5 : Prop :=
  forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH6 : (n = ((@Zlength Int) (text)))) (PreH7 : (k = cursor)) (PreH8 : ((k - 1) > (n - k))) (PreH9 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text)))) (PreH10 : (k <= p)) (PreH11 : (p < n)) (PreH12 : ((0 : Int) <= t)) (PreH13 : (t < (3 * n))) (PreH14 : ((0 : Int) <= (t + 1))) (PreH15 : ((t + 1) < (3 * n))) (PreH16 : (((t + (n - p)) + ((2 * n) - 1)) < (3 * n))) (PreH17 : (t = ((@Zlength (Int × Int)) ((RightWalkPlan (k) (p)))))) (PreH18 : (SolverOutputBridge (3 * n) (RightWalkPlan (k) (p)) t out_before rows)) (PreH19 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH20 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  (charArray.full s n text)
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
  ** (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 (Znth t rows __default))
|--
  “ (((@Zlength Int) ((Znth t rows __default))) = 8) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (k = cursor) ” &&
  “ ((k - 1) > (n - k)) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text))) ” &&
  “ (k <= p) ” &&
  “ (p < n) ” &&
  “ ((0 : Int) <= t) ” &&
  “ (t < (3 * n)) ” &&
  “ ((0 : Int) <= (t + 1)) ” &&
  “ ((t + 1) < (3 * n)) ” &&
  “ (((t + (n - p)) + ((2 * n) - 1)) < (3 * n)) ” &&
  “ (t = ((@Zlength (Int × Int)) ((RightWalkPlan (k) (p))))) ” &&
  “ (SolverOutputBridge (3 * n) (RightWalkPlan (k) (p)) t out_before rows) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8)) ” &&
  “ (((@Zlength Int) ((Znth t rows __default))) = 8) ”
  &&  (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 (Znth t rows __default))
  ** (charArray.full s n text)
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows)

noncomputable def solver_partial_solve_wit_6 : Prop :=
  forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH6 : (n = ((@Zlength Int) (text)))) (PreH7 : (k = cursor)) (PreH8 : ((k - 1) > (n - k))) (PreH9 : (1 <= p)) (PreH10 : (p <= n)) (PreH11 : ((0 : Int) <= t)) (PreH12 : (t < (3 * n))) (PreH13 : ((0 : Int) <= (t + 1))) (PreH14 : ((t + 1) < (3 * n))) (PreH15 : ((p > 1) -> (((0 : Int) <= (t + 2)) ∧ ((t + 2) < (3 * n))))) (PreH16 : ((t + ((2 * p) - 1)) < (3 * n))) (PreH17 : (t = ((@Zlength (Int × Int)) (((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))))))) (PreH18 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text)))) (PreH19 : (SolverOutputBridge (3 * n) ((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))) t out_before rows)) (PreH20 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH21 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  (charArray.full s n text)
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
  ** (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 (Znth t rows __default))
|--
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (k = cursor) ” &&
  “ ((k - 1) > (n - k)) ” &&
  “ (1 <= p) ” &&
  “ (p <= n) ” &&
  “ ((0 : Int) <= t) ” &&
  “ (t < (3 * n)) ” &&
  “ ((0 : Int) <= (t + 1)) ” &&
  “ ((t + 1) < (3 * n)) ” &&
  “ ((p > 1) -> (((0 : Int) <= (t + 2)) ∧ ((t + 2) < (3 * n)))) ” &&
  “ ((t + ((2 * p) - 1)) < (3 * n)) ” &&
  “ (t = ((@Zlength (Int × Int)) (((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p)))))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text))) ” &&
  “ (SolverOutputBridge (3 * n) ((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))) t out_before rows) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8)) ” &&
  “ (((@Zlength Int) ((Znth t rows __default))) = 8) ”
  &&  (((s + ((p - 1) * sizeof(CHAR)))) # Char |-> ((Znth (p - 1) text (0 : Int))))
  ** (charArray.missing_i s (p - 1) (0 : Int) n text)
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
  ** (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 (Znth t rows __default))

noncomputable def solver_partial_solve_wit_7 : Prop :=
  forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH6 : (n = ((@Zlength Int) (text)))) (PreH7 : (k = cursor)) (PreH8 : ((k - 1) > (n - k))) (PreH9 : (1 <= p)) (PreH10 : (p <= n)) (PreH11 : ((0 : Int) <= t)) (PreH12 : (t < (3 * n))) (PreH13 : ((0 : Int) <= (t + 1))) (PreH14 : ((t + 1) < (3 * n))) (PreH15 : ((p > 1) -> (((0 : Int) <= (t + 2)) ∧ ((t + 2) < (3 * n))))) (PreH16 : ((t + ((2 * p) - 1)) < (3 * n))) (PreH17 : (t = ((@Zlength (Int × Int)) (((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))))))) (PreH18 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text)))) (PreH19 : (SolverOutputBridge (3 * n) ((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))) t out_before rows)) (PreH20 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH21 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  (charArray.full s n text)
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
  ** (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 (Znth t rows __default))
|--
  “ (((@Zlength Int) ((Znth t rows __default))) = 8) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (k = cursor) ” &&
  “ ((k - 1) > (n - k)) ” &&
  “ (1 <= p) ” &&
  “ (p <= n) ” &&
  “ ((0 : Int) <= t) ” &&
  “ (t < (3 * n)) ” &&
  “ ((0 : Int) <= (t + 1)) ” &&
  “ ((t + 1) < (3 * n)) ” &&
  “ ((p > 1) -> (((0 : Int) <= (t + 2)) ∧ ((t + 2) < (3 * n)))) ” &&
  “ ((t + ((2 * p) - 1)) < (3 * n)) ” &&
  “ (t = ((@Zlength (Int × Int)) (((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p)))))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text))) ” &&
  “ (SolverOutputBridge (3 * n) ((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))) t out_before rows) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8)) ” &&
  “ (((@Zlength Int) ((Znth t rows __default))) = 8) ”
  &&  (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 (Znth t rows __default))
  ** (charArray.full s n text)
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows)

noncomputable def solver_partial_solve_wit_8 : Prop :=
  forall (cursor : Int) (text : (List Int)) (out_before : (List (List Int))) (s : Int) (n : Int) (k : Int) (out : Int) (rows : (List (List Int))) (p : Int) (t : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= k)) (PreH2 : (k <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63)))) (PreH6 : (n = ((@Zlength Int) (text)))) (PreH7 : (k = cursor)) (PreH8 : ((k - 1) > (n - k))) (PreH9 : (1 < p)) (PreH10 : (p <= n)) (PreH11 : ((0 : Int) <= t)) (PreH12 : (t < (3 * n))) (PreH13 : ((0 : Int) <= (t + 1))) (PreH14 : ((t + 1) < (3 * n))) (PreH15 : ((t + (2 * (p - 1))) < (3 * n))) (PreH16 : (t = ((@Zlength (Int × Int)) ((((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))) ++ ((PrintAction ((Znth (p - 1) text (0 : Int)))) :: (@List.nil (Int × Int)))))))) (PreH17 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text)))) (PreH18 : (SolverOutputBridge (3 * n) (((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))) ++ ((PrintAction ((Znth (p - 1) text (0 : Int)))) :: (@List.nil (Int × Int)))) t out_before rows)) (PreH19 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8))) (PreH20 : (((@Zlength Int) ((Znth t rows __default))) = 8)) ,
  (charArray.full s n text)
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows)
  ** (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 (Znth t rows __default))
|--
  “ (((@Zlength Int) ((Znth t rows __default))) = 8) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((((((65 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 90)) ∨ ((48 <= (Znth j text (0 : Int))) ∧ ((Znth j text (0 : Int)) <= 57))) ∨ ((Znth j text (0 : Int)) = 46)) ∨ ((Znth j text (0 : Int)) = 33)) ∨ ((Znth j text (0 : Int)) = 44)) ∨ ((Znth j text (0 : Int)) = 63))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ (k = cursor) ” &&
  “ ((k - 1) > (n - k)) ” &&
  “ (1 < p) ” &&
  “ (p <= n) ” &&
  “ ((0 : Int) <= t) ” &&
  “ (t < (3 * n)) ” &&
  “ ((0 : Int) <= (t + 1)) ” &&
  “ ((t + 1) < (3 * n)) ” &&
  “ ((t + (2 * (p - 1))) < (3 * n)) ” &&
  “ (t = ((@Zlength (Int × Int)) ((((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))) ++ ((PrintAction ((Znth (p - 1) text (0 : Int)))) :: (@List.nil (Int × Int))))))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.Spec  k text (RightFirstPlan (k) (text))) ” &&
  “ (SolverOutputBridge (3 * n) (((RightWalkPlan (k) (n)) ++ (BackwardSweepPlan (text) (p))) ++ ((PrintAction ((Znth (p - 1) text (0 : Int)))) :: (@List.nil (Int × Int)))) t out_before rows) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (3 * n))) -> (((@Zlength Int) ((Znth i rows __default))) = 8)) ” &&
  “ (((@Zlength Int) ((Znth t rows __default))) = 8) ”
  &&  (charArray.full ((out + (t * (sizeof(CHAR) * 8))) + ((0 : Int) * sizeof(CHAR))) 8 (Znth t rows __default))
  ** (charArray.full s n text)
  ** (charArray2.missing_i out t (0 : Int) (3 * n) 8 rows)


structure VC_Correct : Type where
  proof_of_write_left_safety_wit_1 : write_left_safety_wit_1
  proof_of_write_left_safety_wit_2 : write_left_safety_wit_2
  proof_of_write_left_safety_wit_3 : write_left_safety_wit_3
  proof_of_write_left_safety_wit_4 : write_left_safety_wit_4
  proof_of_write_left_safety_wit_5 : write_left_safety_wit_5
  proof_of_write_left_safety_wit_6 : write_left_safety_wit_6
  proof_of_write_left_safety_wit_7 : write_left_safety_wit_7
  proof_of_write_left_safety_wit_8 : write_left_safety_wit_8
  proof_of_write_left_safety_wit_9 : write_left_safety_wit_9
  proof_of_write_left_safety_wit_10 : write_left_safety_wit_10
  proof_of_write_left_partial_solve_wit_1 : write_left_partial_solve_wit_1
  proof_of_write_left_partial_solve_wit_2 : write_left_partial_solve_wit_2
  proof_of_write_left_partial_solve_wit_3 : write_left_partial_solve_wit_3
  proof_of_write_left_partial_solve_wit_4 : write_left_partial_solve_wit_4
  proof_of_write_left_partial_solve_wit_5 : write_left_partial_solve_wit_5
  proof_of_write_right_safety_wit_1 : write_right_safety_wit_1
  proof_of_write_right_safety_wit_2 : write_right_safety_wit_2
  proof_of_write_right_safety_wit_3 : write_right_safety_wit_3
  proof_of_write_right_safety_wit_4 : write_right_safety_wit_4
  proof_of_write_right_safety_wit_5 : write_right_safety_wit_5
  proof_of_write_right_safety_wit_6 : write_right_safety_wit_6
  proof_of_write_right_safety_wit_7 : write_right_safety_wit_7
  proof_of_write_right_safety_wit_8 : write_right_safety_wit_8
  proof_of_write_right_safety_wit_9 : write_right_safety_wit_9
  proof_of_write_right_safety_wit_10 : write_right_safety_wit_10
  proof_of_write_right_safety_wit_11 : write_right_safety_wit_11
  proof_of_write_right_safety_wit_12 : write_right_safety_wit_12
  proof_of_write_right_partial_solve_wit_1 : write_right_partial_solve_wit_1
  proof_of_write_right_partial_solve_wit_2 : write_right_partial_solve_wit_2
  proof_of_write_right_partial_solve_wit_3 : write_right_partial_solve_wit_3
  proof_of_write_right_partial_solve_wit_4 : write_right_partial_solve_wit_4
  proof_of_write_right_partial_solve_wit_5 : write_right_partial_solve_wit_5
  proof_of_write_right_partial_solve_wit_6 : write_right_partial_solve_wit_6
  proof_of_write_print_safety_wit_1 : write_print_safety_wit_1
  proof_of_write_print_safety_wit_2 : write_print_safety_wit_2
  proof_of_write_print_safety_wit_3 : write_print_safety_wit_3
  proof_of_write_print_safety_wit_4 : write_print_safety_wit_4
  proof_of_write_print_safety_wit_5 : write_print_safety_wit_5
  proof_of_write_print_safety_wit_6 : write_print_safety_wit_6
  proof_of_write_print_safety_wit_7 : write_print_safety_wit_7
  proof_of_write_print_safety_wit_8 : write_print_safety_wit_8
  proof_of_write_print_safety_wit_9 : write_print_safety_wit_9
  proof_of_write_print_safety_wit_10 : write_print_safety_wit_10
  proof_of_write_print_safety_wit_11 : write_print_safety_wit_11
  proof_of_write_print_safety_wit_12 : write_print_safety_wit_12
  proof_of_write_print_safety_wit_13 : write_print_safety_wit_13
  proof_of_write_print_safety_wit_14 : write_print_safety_wit_14
  proof_of_write_print_safety_wit_15 : write_print_safety_wit_15
  proof_of_write_print_partial_solve_wit_1 : write_print_partial_solve_wit_1
  proof_of_write_print_partial_solve_wit_2 : write_print_partial_solve_wit_2
  proof_of_write_print_partial_solve_wit_3 : write_print_partial_solve_wit_3
  proof_of_write_print_partial_solve_wit_4 : write_print_partial_solve_wit_4
  proof_of_write_print_partial_solve_wit_5 : write_print_partial_solve_wit_5
  proof_of_write_print_partial_solve_wit_6 : write_print_partial_solve_wit_6
  proof_of_write_print_partial_solve_wit_7 : write_print_partial_solve_wit_7
  proof_of_write_print_partial_solve_wit_8 : write_print_partial_solve_wit_8
  proof_of_solver_safety_wit_1 : solver_safety_wit_1
  proof_of_solver_safety_wit_2 : solver_safety_wit_2
  proof_of_solver_safety_wit_3 : solver_safety_wit_3
  proof_of_solver_safety_wit_4 : solver_safety_wit_4
  proof_of_solver_safety_wit_5 : solver_safety_wit_5
  proof_of_solver_safety_wit_6 : solver_safety_wit_6
  proof_of_solver_safety_wit_7 : solver_safety_wit_7
  proof_of_solver_safety_wit_8 : solver_safety_wit_8
  proof_of_solver_safety_wit_9 : solver_safety_wit_9
  proof_of_solver_safety_wit_10 : solver_safety_wit_10
  proof_of_solver_safety_wit_11 : solver_safety_wit_11
  proof_of_solver_safety_wit_12 : solver_safety_wit_12
  proof_of_solver_safety_wit_13 : solver_safety_wit_13
  proof_of_solver_safety_wit_14 : solver_safety_wit_14
  proof_of_solver_safety_wit_15 : solver_safety_wit_15
  proof_of_solver_safety_wit_16 : solver_safety_wit_16
  proof_of_solver_safety_wit_17 : solver_safety_wit_17
  proof_of_solver_safety_wit_18 : solver_safety_wit_18
  proof_of_solver_safety_wit_19 : solver_safety_wit_19
  proof_of_solver_safety_wit_20 : solver_safety_wit_20
  proof_of_solver_safety_wit_21 : solver_safety_wit_21
  proof_of_solver_safety_wit_22 : solver_safety_wit_22
  proof_of_solver_safety_wit_23 : solver_safety_wit_23
  proof_of_solver_safety_wit_24 : solver_safety_wit_24
  proof_of_solver_safety_wit_25 : solver_safety_wit_25
  proof_of_solver_safety_wit_26 : solver_safety_wit_26
  proof_of_solver_safety_wit_27 : solver_safety_wit_27
  proof_of_solver_safety_wit_28 : solver_safety_wit_28
  proof_of_solver_safety_wit_29 : solver_safety_wit_29
  proof_of_solver_safety_wit_30 : solver_safety_wit_30
  proof_of_solver_safety_wit_31 : solver_safety_wit_31
  proof_of_solver_safety_wit_32 : solver_safety_wit_32
  proof_of_solver_safety_wit_33 : solver_safety_wit_33
  proof_of_solver_safety_wit_34 : solver_safety_wit_34
  proof_of_solver_safety_wit_35 : solver_safety_wit_35
  proof_of_solver_safety_wit_36 : solver_safety_wit_36
  proof_of_solver_safety_wit_37 : solver_safety_wit_37
  proof_of_solver_safety_wit_38 : solver_safety_wit_38
  proof_of_solver_safety_wit_39 : solver_safety_wit_39
  proof_of_solver_safety_wit_40 : solver_safety_wit_40
  proof_of_solver_safety_wit_41 : solver_safety_wit_41
  proof_of_solver_safety_wit_42 : solver_safety_wit_42
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2
  proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3
  proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4
  proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5
  proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6
  proof_of_solver_partial_solve_wit_7 : solver_partial_solve_wit_7
  proof_of_solver_partial_solve_wit_8 : solver_partial_solve_wit_8
  proof_of_write_left_return_wit_1 : write_left_return_wit_1
  proof_of_write_right_return_wit_1 : write_right_return_wit_1
  proof_of_write_print_return_wit_1 : write_print_return_wit_1
  proof_of_solver_entail_wit_1 : solver_entail_wit_1
  proof_of_solver_entail_wit_2 : solver_entail_wit_2
  proof_of_solver_entail_wit_3 : solver_entail_wit_3
  proof_of_solver_entail_wit_4 : solver_entail_wit_4
  proof_of_solver_entail_wit_5 : solver_entail_wit_5
  proof_of_solver_entail_wit_6 : solver_entail_wit_6
  proof_of_solver_entail_wit_7_1 : solver_entail_wit_7_1
  proof_of_solver_entail_wit_7_2 : solver_entail_wit_7_2
  proof_of_solver_entail_wit_8 : solver_entail_wit_8
  proof_of_solver_entail_wit_9 : solver_entail_wit_9
  proof_of_solver_entail_wit_10 : solver_entail_wit_10
  proof_of_solver_entail_wit_11 : solver_entail_wit_11
  proof_of_solver_entail_wit_12 : solver_entail_wit_12
  proof_of_solver_entail_wit_13 : solver_entail_wit_13
  proof_of_solver_entail_wit_14_1 : solver_entail_wit_14_1
  proof_of_solver_entail_wit_14_2 : solver_entail_wit_14_2
  proof_of_solver_return_wit_1 : solver_return_wit_1
  proof_of_solver_return_wit_2 : solver_return_wit_2

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_goal
