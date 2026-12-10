import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.LLM_bench.Algorithms.euler_theorem_inverse.euler_theorem_inverse_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.euler_theorem_inverse.euler_theorem_inverse_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes
open SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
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

noncomputable def euler_phi_safety_wit_1 : Prop :=
  forall (value : Int) ,
forall (PreH1 : (2 <= value)) (PreH2 : (value <= 46341)) ,
  ((( &( "factor" ) )) # Int |->_)
  ** ((( &( "result" ) )) # Int |-> (value))
  ** ((( &( "value" ) )) # Int |-> (value))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def euler_phi_safety_wit_2 : Prop :=
  forall (value : Int) (value_2 : Int) (result : Int) (factor : Int) ,
forall (PreH1 : (2 <= value)) (PreH2 : (value <= 46341)) (PreH3 : (1 <= value_2)) (PreH4 : (value_2 <= value)) (PreH5 : (1 <= result)) (PreH6 : (result <= value)) (PreH7 : (2 <= factor)) (PreH8 : (factor <= 216)) (PreH9 : (EulerPhiProgress value factor value_2 result)) ,
  ((( &( "value" ) )) # Int |-> (value_2))
  ** ((( &( "result" ) )) # Int |-> (result))
  ** ((( &( "factor" ) )) # Int |-> (factor))
|--
  “ ((factor * factor) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (factor * factor)) ”

noncomputable def euler_phi_safety_wit_3 : Prop :=
  forall (value : Int) (value_2 : Int) (result : Int) (factor : Int) ,
forall (PreH1 : ((factor * factor) <= value_2)) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= factor)) (PreH9 : (factor <= 216)) (PreH10 : (EulerPhiProgress value factor value_2 result)) ,
  ((( &( "value" ) )) # Int |-> (value_2))
  ** ((( &( "result" ) )) # Int |-> (result))
  ** ((( &( "factor" ) )) # Int |-> (factor))
|--
  “ ((value_2 ≠ (INT_MIN)) ∨ (factor ≠ (-1))) ” &&
  “ (factor ≠ (0 : Int)) ”

noncomputable def euler_phi_safety_wit_4 : Prop :=
  forall (value : Int) (value_2 : Int) (result : Int) (factor : Int) ,
forall (PreH1 : ((factor * factor) <= value_2)) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= factor)) (PreH9 : (factor <= 216)) (PreH10 : (EulerPhiProgress value factor value_2 result)) ,
  ((( &( "value" ) )) # Int |-> (value_2))
  ** ((( &( "result" ) )) # Int |-> (result))
  ** ((( &( "factor" ) )) # Int |-> (factor))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def euler_phi_safety_wit_5 : Prop :=
  forall (value : Int) (value_2 : Int) (result : Int) (factor : Int) ,
forall (PreH1 : (2 <= value)) (PreH2 : (value <= 46341)) (PreH3 : (1 <= value_2)) (PreH4 : (value_2 <= value)) (PreH5 : (1 <= result)) (PreH6 : (result <= value)) (PreH7 : (2 <= factor)) (PreH8 : (factor <= 216)) (PreH9 : (EulerPhiRemovalProgress value factor value_2 result)) ,
  ((( &( "value" ) )) # Int |-> (value_2))
  ** ((( &( "result" ) )) # Int |-> (result))
  ** ((( &( "factor" ) )) # Int |-> (factor))
|--
  “ ((value_2 ≠ (INT_MIN)) ∨ (factor ≠ (-1))) ” &&
  “ (factor ≠ (0 : Int)) ”

noncomputable def euler_phi_safety_wit_6 : Prop :=
  forall (value : Int) (value_2 : Int) (result : Int) (factor : Int) ,
forall (PreH1 : (2 <= value)) (PreH2 : (value <= 46341)) (PreH3 : (1 <= value_2)) (PreH4 : (value_2 <= value)) (PreH5 : (1 <= result)) (PreH6 : (result <= value)) (PreH7 : (2 <= factor)) (PreH8 : (factor <= 216)) (PreH9 : (EulerPhiRemovalProgress value factor value_2 result)) ,
  ((( &( "value" ) )) # Int |-> (value_2))
  ** ((( &( "result" ) )) # Int |-> (result))
  ** ((( &( "factor" ) )) # Int |-> (factor))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def euler_phi_safety_wit_7 : Prop :=
  forall (value : Int) (value_2 : Int) (result : Int) (factor : Int) ,
forall (PreH1 : ((Z.rem value_2 factor) = (0 : Int))) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= factor)) (PreH9 : (factor <= 216)) (PreH10 : (EulerPhiRemovalProgress value factor value_2 result)) ,
  ((( &( "value" ) )) # Int |-> (value_2))
  ** ((( &( "result" ) )) # Int |-> (result))
  ** ((( &( "factor" ) )) # Int |-> (factor))
|--
  “ ((value_2 ≠ (INT_MIN)) ∨ (factor ≠ (-1))) ” &&
  “ (factor ≠ (0 : Int)) ”

noncomputable def euler_phi_safety_wit_8 : Prop :=
  (
forall (value : Int) (value_2 : Int) (result : Int) (factor : Int) ,
forall (PreH1 : ((Z.rem value_2 factor) ≠ (0 : Int))) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= factor)) (PreH9 : (factor <= 216)) (PreH10 : (EulerPhiRemovalProgress value factor value_2 result)) ,
  ((( &( "value" ) )) # Int |-> (value_2))
  ** ((( &( "result" ) )) # Int |-> (result))
  ** ((( &( "factor" ) )) # Int |-> (factor))
|--
  “ (((Z.quot result factor) * (factor - 1)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.quot result factor) * (factor - 1))) ”
) ∨
(
forall (value : Int) (value_2 : Int) (result : Int) (factor : Int) ,
forall (PreH1 : ((Z.rem value_2 factor) ≠ (0 : Int))) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= factor)) (PreH9 : (factor <= 216)) (PreH10 : (EulerPhiRemovalProgress value factor value_2 result)) ,
  ((( &( "value" ) )) # Int |-> (value_2))
  ** ((( &( "result" ) )) # Int |-> (result))
  ** ((( &( "factor" ) )) # Int |-> (factor))
|--
  “ (((Z.quot result factor) * (factor - 1)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.quot result factor) * (factor - 1))) ”
)

noncomputable def euler_phi_safety_wit_8_split_goal_1 : Prop :=
  forall (value : Int) (value_2 : Int) (result : Int) (factor : Int) ,
forall (PreH1 : ((Z.rem value_2 factor) ≠ (0 : Int))) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= factor)) (PreH9 : (factor <= 216)) (PreH10 : (EulerPhiRemovalProgress value factor value_2 result)) ,
  ((( &( "value" ) )) # Int |-> (value_2))
  ** ((( &( "result" ) )) # Int |-> (result))
  ** ((( &( "factor" ) )) # Int |-> (factor))
|--
  “ (((Z.quot result factor) * (factor - 1)) <= INT_MAX) ”

noncomputable def euler_phi_safety_wit_8_split_goal_2 : Prop :=
  forall (value : Int) (value_2 : Int) (result : Int) (factor : Int) ,
forall (PreH1 : ((Z.rem value_2 factor) ≠ (0 : Int))) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= factor)) (PreH9 : (factor <= 216)) (PreH10 : (EulerPhiRemovalProgress value factor value_2 result)) ,
  ((( &( "value" ) )) # Int |-> (value_2))
  ** ((( &( "result" ) )) # Int |-> (result))
  ** ((( &( "factor" ) )) # Int |-> (factor))
|--
  “ ((INT_MIN) <= ((Z.quot result factor) * (factor - 1))) ”

noncomputable def euler_phi_safety_wit_9 : Prop :=
  forall (value : Int) (value_2 : Int) (result : Int) (factor : Int) ,
forall (PreH1 : ((Z.rem value_2 factor) ≠ (0 : Int))) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= factor)) (PreH9 : (factor <= 216)) (PreH10 : (EulerPhiRemovalProgress value factor value_2 result)) ,
  ((( &( "value" ) )) # Int |-> (value_2))
  ** ((( &( "result" ) )) # Int |-> (result))
  ** ((( &( "factor" ) )) # Int |-> (factor))
|--
  “ ((factor - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (factor - 1)) ”

noncomputable def euler_phi_safety_wit_10 : Prop :=
  forall (value : Int) (value_2 : Int) (result : Int) (factor : Int) ,
forall (PreH1 : ((Z.rem value_2 factor) ≠ (0 : Int))) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= factor)) (PreH9 : (factor <= 216)) (PreH10 : (EulerPhiRemovalProgress value factor value_2 result)) ,
  ((( &( "value" ) )) # Int |-> (value_2))
  ** ((( &( "result" ) )) # Int |-> (result))
  ** ((( &( "factor" ) )) # Int |-> (factor))
|--
  “ ((result ≠ (INT_MIN)) ∨ (factor ≠ (-1))) ” &&
  “ (factor ≠ (0 : Int)) ”

noncomputable def euler_phi_safety_wit_11 : Prop :=
  forall (value : Int) (value_2 : Int) (result : Int) (factor : Int) ,
forall (PreH1 : ((Z.rem value_2 factor) ≠ (0 : Int))) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= factor)) (PreH9 : (factor <= 216)) (PreH10 : (EulerPhiRemovalProgress value factor value_2 result)) ,
  ((( &( "value" ) )) # Int |-> (value_2))
  ** ((( &( "result" ) )) # Int |-> (result))
  ** ((( &( "factor" ) )) # Int |-> (factor))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def euler_phi_safety_wit_12 : Prop :=
  forall (value : Int) (value_2 : Int) (result : Int) (factor : Int) ,
forall (PreH1 : ((Z.rem value_2 factor) ≠ (0 : Int))) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= factor)) (PreH9 : (factor <= 216)) (PreH10 : (EulerPhiRemovalProgress value factor value_2 result)) ,
  ((( &( "value" ) )) # Int |-> (value_2))
  ** ((( &( "result" ) )) # Int |-> (((Z.quot result factor) * (factor - 1))))
  ** ((( &( "factor" ) )) # Int |-> (factor))
|--
  “ ((factor + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (factor + 1)) ”

noncomputable def euler_phi_safety_wit_13 : Prop :=
  forall (value : Int) (value_2 : Int) (result : Int) (factor : Int) ,
forall (PreH1 : ((Z.rem value_2 factor) ≠ (0 : Int))) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= factor)) (PreH9 : (factor <= 216)) (PreH10 : (EulerPhiRemovalProgress value factor value_2 result)) ,
  ((( &( "value" ) )) # Int |-> (value_2))
  ** ((( &( "result" ) )) # Int |-> (((Z.quot result factor) * (factor - 1))))
  ** ((( &( "factor" ) )) # Int |-> (factor))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def euler_phi_safety_wit_14 : Prop :=
  forall (value : Int) (value_2 : Int) (result : Int) (factor : Int) ,
forall (PreH1 : ((Z.rem value_2 factor) ≠ (0 : Int))) (PreH2 : ((factor * factor) <= value_2)) (PreH3 : (2 <= value)) (PreH4 : (value <= 46341)) (PreH5 : (1 <= value_2)) (PreH6 : (value_2 <= value)) (PreH7 : (1 <= result)) (PreH8 : (result <= value)) (PreH9 : (2 <= factor)) (PreH10 : (factor <= 216)) (PreH11 : (EulerPhiProgress value factor value_2 result)) ,
  ((( &( "value" ) )) # Int |-> (value_2))
  ** ((( &( "result" ) )) # Int |-> (result))
  ** ((( &( "factor" ) )) # Int |-> (factor))
|--
  “ ((factor + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (factor + 1)) ”

noncomputable def euler_phi_safety_wit_15 : Prop :=
  forall (value : Int) (value_2 : Int) (result : Int) (factor : Int) ,
forall (PreH1 : ((Z.rem value_2 factor) ≠ (0 : Int))) (PreH2 : ((factor * factor) <= value_2)) (PreH3 : (2 <= value)) (PreH4 : (value <= 46341)) (PreH5 : (1 <= value_2)) (PreH6 : (value_2 <= value)) (PreH7 : (1 <= result)) (PreH8 : (result <= value)) (PreH9 : (2 <= factor)) (PreH10 : (factor <= 216)) (PreH11 : (EulerPhiProgress value factor value_2 result)) ,
  ((( &( "value" ) )) # Int |-> (value_2))
  ** ((( &( "result" ) )) # Int |-> (result))
  ** ((( &( "factor" ) )) # Int |-> (factor))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def euler_phi_safety_wit_16 : Prop :=
  forall (value : Int) (frontier : Int) (value_2 : Int) (result : Int) ,
forall (PreH1 : (2 <= value)) (PreH2 : (value <= 46341)) (PreH3 : (1 <= value_2)) (PreH4 : (value_2 <= value)) (PreH5 : (1 <= result)) (PreH6 : (result <= value)) (PreH7 : (2 <= frontier)) (PreH8 : (frontier <= 216)) (PreH9 : ((frontier * frontier) > value_2)) (PreH10 : ((Z.rem result value_2) = (0 : Int))) (PreH11 : (1 <= (Z.quot result value_2))) (PreH12 : ((0 : Int) <= ((Z.quot result value_2) * (value_2 - 1)))) (PreH13 : (((Z.quot result value_2) * (value_2 - 1)) <= value)) (PreH14 : (EulerPhiProgress value frontier value_2 result)) ,
  ((( &( "value" ) )) # Int |-> (value_2))
  ** ((( &( "result" ) )) # Int |-> (result))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def euler_phi_safety_wit_17 : Prop :=
  forall (value : Int) (frontier : Int) (value_2 : Int) (result : Int) ,
forall (PreH1 : (2 <= value)) (PreH2 : (value <= 46341)) (PreH3 : (1 <= value_2)) (PreH4 : (value_2 <= value)) (PreH5 : (1 <= result)) (PreH6 : (result <= value)) (PreH7 : (2 <= frontier)) (PreH8 : (frontier <= 216)) (PreH9 : ((frontier * frontier) > value_2)) (PreH10 : (value_2 = 1)) (PreH11 : (EulerPhiProgress value frontier value_2 result)) ,
  ((( &( "value" ) )) # Int |-> (value_2))
  ** ((( &( "result" ) )) # Int |-> (result))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def euler_phi_safety_wit_18 : Prop :=
  forall (value : Int) (frontier : Int) (value_2 : Int) (result : Int) ,
forall (PreH1 : (value_2 ≠ 1)) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= frontier)) (PreH9 : (frontier <= 216)) (PreH10 : ((frontier * frontier) > value_2)) (PreH11 : (value_2 = 1)) (PreH12 : (EulerPhiProgress value frontier value_2 result)) ,
  ((( &( "value" ) )) # Int |-> (value_2))
  ** ((( &( "result" ) )) # Int |-> (result))
|--
  “ False ”

noncomputable def euler_phi_safety_wit_19 : Prop :=
  forall (value : Int) (frontier : Int) (value_2 : Int) (result : Int) ,
forall (PreH1 : (value_2 ≠ 1)) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= frontier)) (PreH9 : (frontier <= 216)) (PreH10 : ((frontier * frontier) > value_2)) (PreH11 : ((Z.rem result value_2) = (0 : Int))) (PreH12 : (1 <= (Z.quot result value_2))) (PreH13 : ((0 : Int) <= ((Z.quot result value_2) * (value_2 - 1)))) (PreH14 : (((Z.quot result value_2) * (value_2 - 1)) <= value)) (PreH15 : (EulerPhiProgress value frontier value_2 result)) ,
  ((( &( "value" ) )) # Int |-> (value_2))
  ** ((( &( "result" ) )) # Int |-> (result))
|--
  “ (((Z.quot result value_2) * (value_2 - 1)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.quot result value_2) * (value_2 - 1))) ”

noncomputable def euler_phi_safety_wit_20 : Prop :=
  forall (value : Int) (frontier : Int) (value_2 : Int) (result : Int) ,
forall (PreH1 : (value_2 ≠ 1)) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= frontier)) (PreH9 : (frontier <= 216)) (PreH10 : ((frontier * frontier) > value_2)) (PreH11 : ((Z.rem result value_2) = (0 : Int))) (PreH12 : (1 <= (Z.quot result value_2))) (PreH13 : ((0 : Int) <= ((Z.quot result value_2) * (value_2 - 1)))) (PreH14 : (((Z.quot result value_2) * (value_2 - 1)) <= value)) (PreH15 : (EulerPhiProgress value frontier value_2 result)) ,
  ((( &( "value" ) )) # Int |-> (value_2))
  ** ((( &( "result" ) )) # Int |-> (result))
|--
  “ ((value_2 - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (value_2 - 1)) ”

noncomputable def euler_phi_safety_wit_21 : Prop :=
  forall (value : Int) (frontier : Int) (value_2 : Int) (result : Int) ,
forall (PreH1 : (value_2 ≠ 1)) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= frontier)) (PreH9 : (frontier <= 216)) (PreH10 : ((frontier * frontier) > value_2)) (PreH11 : ((Z.rem result value_2) = (0 : Int))) (PreH12 : (1 <= (Z.quot result value_2))) (PreH13 : ((0 : Int) <= ((Z.quot result value_2) * (value_2 - 1)))) (PreH14 : (((Z.quot result value_2) * (value_2 - 1)) <= value)) (PreH15 : (EulerPhiProgress value frontier value_2 result)) ,
  ((( &( "value" ) )) # Int |-> (value_2))
  ** ((( &( "result" ) )) # Int |-> (result))
|--
  “ ((result ≠ (INT_MIN)) ∨ (value_2 ≠ (-1))) ” &&
  “ (value_2 ≠ (0 : Int)) ”

noncomputable def euler_phi_safety_wit_22 : Prop :=
  forall (value : Int) (frontier : Int) (value_2 : Int) (result : Int) ,
forall (PreH1 : (value_2 ≠ 1)) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= frontier)) (PreH9 : (frontier <= 216)) (PreH10 : ((frontier * frontier) > value_2)) (PreH11 : ((Z.rem result value_2) = (0 : Int))) (PreH12 : (1 <= (Z.quot result value_2))) (PreH13 : ((0 : Int) <= ((Z.quot result value_2) * (value_2 - 1)))) (PreH14 : (((Z.quot result value_2) * (value_2 - 1)) <= value)) (PreH15 : (EulerPhiProgress value frontier value_2 result)) ,
  ((( &( "value" ) )) # Int |-> (value_2))
  ** ((( &( "result" ) )) # Int |-> (result))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def euler_phi_entail_wit_1 : Prop :=
  (
forall (value : Int) ,
forall (PreH1 : (2 <= value)) (PreH2 : (value <= 46341)) ,
  TT && emp 
|--
  “ (2 <= value) ” &&
  “ (value <= 46341) ” &&
  “ (1 <= value) ” &&
  “ (value <= value) ” &&
  “ (1 <= value) ” &&
  “ (value <= value) ” &&
  “ (2 <= 2) ” &&
  “ (2 <= 216) ” &&
  “ (EulerPhiProgress value 2 value value) ”
  &&  emp
) ∨
(
forall (value : Int) ,
forall (PreH1 : (2 <= value)) (PreH2 : (value <= 46341)) ,
  TT && emp 
|--
  “ (EulerPhiProgress value 2 value value) ”
  &&  emp
)

noncomputable def euler_phi_entail_wit_1_split_goal_1 : Prop :=
  forall (value : Int) ,
forall (PreH1 : (2 <= value)) (PreH2 : (value <= 46341)) ,
  (EulerPhiProgress value 2 value value)

noncomputable def euler_phi_entail_wit_2 : Prop :=
  (
forall (value : Int) (value_2 : Int) (result : Int) (factor : Int) ,
forall (PreH1 : ((Z.rem value_2 factor) = (0 : Int))) (PreH2 : ((factor * factor) <= value_2)) (PreH3 : (2 <= value)) (PreH4 : (value <= 46341)) (PreH5 : (1 <= value_2)) (PreH6 : (value_2 <= value)) (PreH7 : (1 <= result)) (PreH8 : (result <= value)) (PreH9 : (2 <= factor)) (PreH10 : (factor <= 216)) (PreH11 : (EulerPhiProgress value factor value_2 result)) ,
  TT && emp 
|--
  “ (2 <= value) ” &&
  “ (value <= 46341) ” &&
  “ (1 <= value_2) ” &&
  “ (value_2 <= value) ” &&
  “ (1 <= result) ” &&
  “ (result <= value) ” &&
  “ (2 <= factor) ” &&
  “ (factor <= 216) ” &&
  “ (EulerPhiRemovalProgress value factor value_2 result) ”
  &&  emp
) ∨
(
forall (value : Int) (value_2 : Int) (result : Int) (factor : Int) ,
forall (PreH1 : ((Z.rem value_2 factor) = (0 : Int))) (PreH2 : ((factor * factor) <= value_2)) (PreH3 : (2 <= value)) (PreH4 : (value <= 46341)) (PreH5 : (1 <= value_2)) (PreH6 : (value_2 <= value)) (PreH7 : (1 <= result)) (PreH8 : (result <= value)) (PreH9 : (2 <= factor)) (PreH10 : (factor <= 216)) (PreH11 : (EulerPhiProgress value factor value_2 result)) ,
  TT && emp 
|--
  “ (EulerPhiRemovalProgress value factor value_2 result) ”
  &&  emp
)

noncomputable def euler_phi_entail_wit_2_split_goal_1 : Prop :=
  forall (value : Int) (value_2 : Int) (result : Int) (factor : Int) ,
forall (PreH1 : ((Z.rem value_2 factor) = (0 : Int))) (PreH2 : ((factor * factor) <= value_2)) (PreH3 : (2 <= value)) (PreH4 : (value <= 46341)) (PreH5 : (1 <= value_2)) (PreH6 : (value_2 <= value)) (PreH7 : (1 <= result)) (PreH8 : (result <= value)) (PreH9 : (2 <= factor)) (PreH10 : (factor <= 216)) (PreH11 : (EulerPhiProgress value factor value_2 result)) ,
  (EulerPhiRemovalProgress value factor value_2 result)

noncomputable def euler_phi_entail_wit_3 : Prop :=
  (
forall (value : Int) (value_2 : Int) (result : Int) (factor : Int) ,
forall (PreH1 : ((Z.rem value_2 factor) = (0 : Int))) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= factor)) (PreH9 : (factor <= 216)) (PreH10 : (EulerPhiRemovalProgress value factor value_2 result)) ,
  TT && emp 
|--
  “ (2 <= value) ” &&
  “ (value <= 46341) ” &&
  “ (1 <= (Z.quot value_2 factor)) ” &&
  “ ((Z.quot value_2 factor) <= value) ” &&
  “ (1 <= result) ” &&
  “ (result <= value) ” &&
  “ (2 <= factor) ” &&
  “ (factor <= 216) ” &&
  “ (EulerPhiRemovalProgress value factor (Z.quot value_2 factor) result) ”
  &&  emp
) ∨
(
forall (value : Int) (value_2 : Int) (result : Int) (factor : Int) ,
forall (PreH1 : ((Z.rem value_2 factor) = (0 : Int))) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= factor)) (PreH9 : (factor <= 216)) (PreH10 : (EulerPhiRemovalProgress value factor value_2 result)) ,
  TT && emp 
|--
  “ (EulerPhiRemovalProgress value factor (Z.quot value_2 factor) result) ” &&
  “ ((Z.quot value_2 factor) <= value) ” &&
  “ (1 <= (Z.quot value_2 factor)) ”
  &&  emp
)

noncomputable def euler_phi_entail_wit_3_split_goal_1 : Prop :=
  forall (value : Int) (value_2 : Int) (result : Int) (factor : Int) ,
forall (PreH1 : ((Z.rem value_2 factor) = (0 : Int))) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= factor)) (PreH9 : (factor <= 216)) (PreH10 : (EulerPhiRemovalProgress value factor value_2 result)) ,
  (EulerPhiRemovalProgress value factor (Z.quot value_2 factor) result)

noncomputable def euler_phi_entail_wit_3_split_goal_2 : Prop :=
  forall (value : Int) (value_2 : Int) (result : Int) (factor : Int) ,
forall (PreH1 : ((Z.rem value_2 factor) = (0 : Int))) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= factor)) (PreH9 : (factor <= 216)) (PreH10 : (EulerPhiRemovalProgress value factor value_2 result)) ,
  ((Z.quot value_2 factor) <= value)

noncomputable def euler_phi_entail_wit_3_split_goal_3 : Prop :=
  forall (value : Int) (value_2 : Int) (result : Int) (factor : Int) ,
forall (PreH1 : ((Z.rem value_2 factor) = (0 : Int))) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= factor)) (PreH9 : (factor <= 216)) (PreH10 : (EulerPhiRemovalProgress value factor value_2 result)) ,
  (1 <= (Z.quot value_2 factor))

noncomputable def euler_phi_entail_wit_4_1 : Prop :=
  (
forall (value : Int) (value_2 : Int) (result : Int) (factor : Int) ,
forall (PreH1 : ((Z.rem value_2 factor) ≠ (0 : Int))) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= factor)) (PreH9 : (factor <= 216)) (PreH10 : (EulerPhiRemovalProgress value factor value_2 result)) ,
  TT && emp 
|--
  “ (2 <= value) ” &&
  “ (value <= 46341) ” &&
  “ (1 <= value_2) ” &&
  “ (value_2 <= value) ” &&
  “ (1 <= ((Z.quot result factor) * (factor - 1))) ” &&
  “ (((Z.quot result factor) * (factor - 1)) <= value) ” &&
  “ (2 <= (factor + 1)) ” &&
  “ ((factor + 1) <= 216) ” &&
  “ (EulerPhiProgress value (factor + 1) value_2 ((Z.quot result factor) * (factor - 1))) ”
  &&  emp
) ∨
(
forall (value : Int) (value_2 : Int) (result : Int) (factor : Int) ,
forall (PreH1 : ((Z.rem value_2 factor) ≠ (0 : Int))) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= factor)) (PreH9 : (factor <= 216)) (PreH10 : (EulerPhiRemovalProgress value factor value_2 result)) ,
  TT && emp 
|--
  “ (EulerPhiProgress value (factor + 1) value_2 ((Z.quot result factor) * (factor - 1))) ” &&
  “ ((factor + 1) <= 216) ” &&
  “ (((Z.quot result factor) * (factor - 1)) <= value) ” &&
  “ (1 <= ((Z.quot result factor) * (factor - 1))) ”
  &&  emp
)

noncomputable def euler_phi_entail_wit_4_1_split_goal_1 : Prop :=
  forall (value : Int) (value_2 : Int) (result : Int) (factor : Int) ,
forall (PreH1 : ((Z.rem value_2 factor) ≠ (0 : Int))) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= factor)) (PreH9 : (factor <= 216)) (PreH10 : (EulerPhiRemovalProgress value factor value_2 result)) ,
  (EulerPhiProgress value (factor + 1) value_2 ((Z.quot result factor) * (factor - 1)))

noncomputable def euler_phi_entail_wit_4_1_split_goal_2 : Prop :=
  forall (value : Int) (value_2 : Int) (result : Int) (factor : Int) ,
forall (PreH1 : ((Z.rem value_2 factor) ≠ (0 : Int))) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= factor)) (PreH9 : (factor <= 216)) (PreH10 : (EulerPhiRemovalProgress value factor value_2 result)) ,
  ((factor + 1) <= 216)

noncomputable def euler_phi_entail_wit_4_1_split_goal_3 : Prop :=
  forall (value : Int) (value_2 : Int) (result : Int) (factor : Int) ,
forall (PreH1 : ((Z.rem value_2 factor) ≠ (0 : Int))) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= factor)) (PreH9 : (factor <= 216)) (PreH10 : (EulerPhiRemovalProgress value factor value_2 result)) ,
  (((Z.quot result factor) * (factor - 1)) <= value)

noncomputable def euler_phi_entail_wit_4_1_split_goal_4 : Prop :=
  forall (value : Int) (value_2 : Int) (result : Int) (factor : Int) ,
forall (PreH1 : ((Z.rem value_2 factor) ≠ (0 : Int))) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= factor)) (PreH9 : (factor <= 216)) (PreH10 : (EulerPhiRemovalProgress value factor value_2 result)) ,
  (1 <= ((Z.quot result factor) * (factor - 1)))

noncomputable def euler_phi_entail_wit_4_2 : Prop :=
  (
forall (value : Int) (value_2 : Int) (result : Int) (factor : Int) ,
forall (PreH1 : ((Z.rem value_2 factor) ≠ (0 : Int))) (PreH2 : ((factor * factor) <= value_2)) (PreH3 : (2 <= value)) (PreH4 : (value <= 46341)) (PreH5 : (1 <= value_2)) (PreH6 : (value_2 <= value)) (PreH7 : (1 <= result)) (PreH8 : (result <= value)) (PreH9 : (2 <= factor)) (PreH10 : (factor <= 216)) (PreH11 : (EulerPhiProgress value factor value_2 result)) ,
  TT && emp 
|--
  “ (2 <= value) ” &&
  “ (value <= 46341) ” &&
  “ (1 <= value_2) ” &&
  “ (value_2 <= value) ” &&
  “ (1 <= result) ” &&
  “ (result <= value) ” &&
  “ (2 <= (factor + 1)) ” &&
  “ ((factor + 1) <= 216) ” &&
  “ (EulerPhiProgress value (factor + 1) value_2 result) ”
  &&  emp
) ∨
(
forall (value : Int) (value_2 : Int) (result : Int) (factor : Int) ,
forall (PreH1 : ((Z.rem value_2 factor) ≠ (0 : Int))) (PreH2 : ((factor * factor) <= value_2)) (PreH3 : (2 <= value)) (PreH4 : (value <= 46341)) (PreH5 : (1 <= value_2)) (PreH6 : (value_2 <= value)) (PreH7 : (1 <= result)) (PreH8 : (result <= value)) (PreH9 : (2 <= factor)) (PreH10 : (factor <= 216)) (PreH11 : (EulerPhiProgress value factor value_2 result)) ,
  TT && emp 
|--
  “ (EulerPhiProgress value (factor + 1) value_2 result) ”
  &&  emp
)

noncomputable def euler_phi_entail_wit_4_2_split_goal_1 : Prop :=
  forall (value : Int) (value_2 : Int) (result : Int) (factor : Int) ,
forall (PreH1 : ((Z.rem value_2 factor) ≠ (0 : Int))) (PreH2 : ((factor * factor) <= value_2)) (PreH3 : (2 <= value)) (PreH4 : (value <= 46341)) (PreH5 : (1 <= value_2)) (PreH6 : (value_2 <= value)) (PreH7 : (1 <= result)) (PreH8 : (result <= value)) (PreH9 : (2 <= factor)) (PreH10 : (factor <= 216)) (PreH11 : (EulerPhiProgress value factor value_2 result)) ,
  (EulerPhiProgress value (factor + 1) value_2 result)

noncomputable def euler_phi_entail_wit_5 : Prop :=
  forall (value : Int) (value_2 : Int) (result : Int) (factor : Int) ,
forall (PreH1 : ((factor * factor) > value_2)) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= factor)) (PreH9 : (factor <= 216)) (PreH10 : (EulerPhiProgress value factor value_2 result)) ,
  TT && emp 
|--
  (EX frontier : Int,
  “ (2 <= value) ” &&
  “ (value <= 46341) ” &&
  “ (1 <= value_2) ” &&
  “ (value_2 <= value) ” &&
  “ (1 <= result) ” &&
  “ (result <= value) ” &&
  “ (2 <= frontier) ” &&
  “ (frontier <= 216) ” &&
  “ ((frontier * frontier) > value_2) ” &&
  “ ((Z.rem result value_2) = (0 : Int)) ” &&
  “ (1 <= (Z.quot result value_2)) ” &&
  “ ((0 : Int) <= ((Z.quot result value_2) * (value_2 - 1))) ” &&
  “ (((Z.quot result value_2) * (value_2 - 1)) <= value) ” &&
  “ (EulerPhiProgress value frontier value_2 result) ”
  &&  emp)
  ||
  (EX frontier : Int,
  “ (2 <= value) ” &&
  “ (value <= 46341) ” &&
  “ (1 <= value_2) ” &&
  “ (value_2 <= value) ” &&
  “ (1 <= result) ” &&
  “ (result <= value) ” &&
  “ (2 <= frontier) ” &&
  “ (frontier <= 216) ” &&
  “ ((frontier * frontier) > value_2) ” &&
  “ (value_2 = 1) ” &&
  “ (EulerPhiProgress value frontier value_2 result) ”
  &&  emp)

noncomputable def euler_phi_return_wit_1 : Prop :=
  (
forall (value : Int) (frontier : Int) (value_2 : Int) (result : Int) ,
forall (PreH1 : (value_2 ≠ 1)) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= frontier)) (PreH9 : (frontier <= 216)) (PreH10 : ((frontier * frontier) > value_2)) (PreH11 : ((Z.rem result value_2) = (0 : Int))) (PreH12 : (1 <= (Z.quot result value_2))) (PreH13 : ((0 : Int) <= ((Z.quot result value_2) * (value_2 - 1)))) (PreH14 : (((Z.quot result value_2) * (value_2 - 1)) <= value)) (PreH15 : (EulerPhiProgress value frontier value_2 result)) ,
  TT && emp 
|--
  “ (1 <= ((Z.quot result value_2) * (value_2 - 1))) ” &&
  “ (((Z.quot result value_2) * (value_2 - 1)) <= value) ” &&
  “ (EulerPhi value ((Z.quot result value_2) * (value_2 - 1))) ”
  &&  emp
) ∨
(
forall (value : Int) (frontier : Int) (value_2 : Int) (result : Int) ,
forall (PreH1 : (value_2 ≠ 1)) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= frontier)) (PreH9 : (frontier <= 216)) (PreH10 : ((frontier * frontier) > value_2)) (PreH11 : ((Z.rem result value_2) = (0 : Int))) (PreH12 : (1 <= (Z.quot result value_2))) (PreH13 : ((0 : Int) <= ((Z.quot result value_2) * (value_2 - 1)))) (PreH14 : (((Z.quot result value_2) * (value_2 - 1)) <= value)) (PreH15 : (EulerPhiProgress value frontier value_2 result)) ,
  TT && emp 
|--
  “ (EulerPhi value ((Z.quot result value_2) * (value_2 - 1))) ”
  &&  emp
)

noncomputable def euler_phi_return_wit_1_split_goal_1 : Prop :=
  forall (value : Int) (frontier : Int) (value_2 : Int) (result : Int) ,
forall (PreH1 : (value_2 ≠ 1)) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= frontier)) (PreH9 : (frontier <= 216)) (PreH10 : ((frontier * frontier) > value_2)) (PreH11 : ((Z.rem result value_2) = (0 : Int))) (PreH12 : (1 <= (Z.quot result value_2))) (PreH13 : ((0 : Int) <= ((Z.quot result value_2) * (value_2 - 1)))) (PreH14 : (((Z.quot result value_2) * (value_2 - 1)) <= value)) (PreH15 : (EulerPhiProgress value frontier value_2 result)) ,
  (EulerPhi value ((Z.quot result value_2) * (value_2 - 1)))

noncomputable def euler_phi_return_wit_2 : Prop :=
  (
forall (value : Int) (frontier : Int) (value_2 : Int) (result : Int) ,
forall (PreH1 : (value_2 = 1)) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= frontier)) (PreH9 : (frontier <= 216)) (PreH10 : ((frontier * frontier) > value_2)) (PreH11 : ((Z.rem result value_2) = (0 : Int))) (PreH12 : (1 <= (Z.quot result value_2))) (PreH13 : ((0 : Int) <= ((Z.quot result value_2) * (value_2 - 1)))) (PreH14 : (((Z.quot result value_2) * (value_2 - 1)) <= value)) (PreH15 : (EulerPhiProgress value frontier value_2 result)) ,
  TT && emp 
|--
  “ (1 <= result) ” &&
  “ (result <= value) ” &&
  “ (EulerPhi value result) ”
  &&  emp
) ∨
(
forall (value : Int) (frontier : Int) (value_2 : Int) (result : Int) ,
forall (PreH1 : (value_2 = 1)) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= frontier)) (PreH9 : (frontier <= 216)) (PreH10 : ((frontier * frontier) > value_2)) (PreH11 : ((Z.rem result value_2) = (0 : Int))) (PreH12 : (1 <= (Z.quot result value_2))) (PreH13 : ((0 : Int) <= ((Z.quot result value_2) * (value_2 - 1)))) (PreH14 : (((Z.quot result value_2) * (value_2 - 1)) <= value)) (PreH15 : (EulerPhiProgress value frontier value_2 result)) ,
  TT && emp 
|--
  “ (EulerPhi value result) ”
  &&  emp
)

noncomputable def euler_phi_return_wit_2_split_goal_1 : Prop :=
  forall (value : Int) (frontier : Int) (value_2 : Int) (result : Int) ,
forall (PreH1 : (value_2 = 1)) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= frontier)) (PreH9 : (frontier <= 216)) (PreH10 : ((frontier * frontier) > value_2)) (PreH11 : ((Z.rem result value_2) = (0 : Int))) (PreH12 : (1 <= (Z.quot result value_2))) (PreH13 : ((0 : Int) <= ((Z.quot result value_2) * (value_2 - 1)))) (PreH14 : (((Z.quot result value_2) * (value_2 - 1)) <= value)) (PreH15 : (EulerPhiProgress value frontier value_2 result)) ,
  (EulerPhi value result)

noncomputable def euler_phi_return_wit_3 : Prop :=
  (
forall (value : Int) (frontier : Int) (value_2 : Int) (result : Int) ,
forall (PreH1 : (value_2 = 1)) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= frontier)) (PreH9 : (frontier <= 216)) (PreH10 : ((frontier * frontier) > value_2)) (PreH11 : (value_2 = 1)) (PreH12 : (EulerPhiProgress value frontier value_2 result)) ,
  TT && emp 
|--
  “ (1 <= result) ” &&
  “ (result <= value) ” &&
  “ (EulerPhi value result) ”
  &&  emp
) ∨
(
forall (value : Int) (frontier : Int) (value_2 : Int) (result : Int) ,
forall (PreH1 : (value_2 = 1)) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= frontier)) (PreH9 : (frontier <= 216)) (PreH10 : ((frontier * frontier) > value_2)) (PreH11 : (value_2 = 1)) (PreH12 : (EulerPhiProgress value frontier value_2 result)) ,
  TT && emp 
|--
  “ (EulerPhi value result) ”
  &&  emp
)

noncomputable def euler_phi_return_wit_3_split_goal_1 : Prop :=
  forall (value : Int) (frontier : Int) (value_2 : Int) (result : Int) ,
forall (PreH1 : (value_2 = 1)) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= frontier)) (PreH9 : (frontier <= 216)) (PreH10 : ((frontier * frontier) > value_2)) (PreH11 : (value_2 = 1)) (PreH12 : (EulerPhiProgress value frontier value_2 result)) ,
  (EulerPhi value result)

noncomputable def modular_power_safety_wit_1 : Prop :=
  forall (base : Int) (exponent : Int) (modulus : Int) ,
forall (PreH1 : ((0 : Int) <= base)) (PreH2 : (base < modulus)) (PreH3 : ((0 : Int) <= exponent)) (PreH4 : (2 <= modulus)) (PreH5 : (modulus <= 46341)) ,
  ((( &( "result" ) )) # Int |->_)
  ** ((( &( "base" ) )) # Int |-> (base))
  ** ((( &( "exponent" ) )) # Int |-> (exponent))
  ** ((( &( "modulus" ) )) # Int |-> (modulus))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def modular_power_safety_wit_2 : Prop :=
  forall (base : Int) (exponent : Int) (modulus : Int) (base_2 : Int) (exponent_2 : Int) (result : Int) ,
forall (PreH1 : (2 <= modulus)) (PreH2 : (modulus <= 46341)) (PreH3 : ((0 : Int) <= base_2)) (PreH4 : (base_2 < modulus)) (PreH5 : ((0 : Int) <= exponent_2)) (PreH6 : ((0 : Int) <= result)) (PreH7 : (result < modulus)) (PreH8 : (EulerModularPowerProgress base exponent modulus base_2 exponent_2 result)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "base" ) )) # Int |-> (base_2))
  ** ((( &( "exponent" ) )) # Int |-> (exponent_2))
  ** ((( &( "result" ) )) # Int |-> (result))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def modular_power_safety_wit_3 : Prop :=
  forall (base : Int) (exponent : Int) (modulus : Int) (base_2 : Int) (exponent_2 : Int) (result : Int) ,
forall (PreH1 : (exponent_2 > (0 : Int))) (PreH2 : (2 <= modulus)) (PreH3 : (modulus <= 46341)) (PreH4 : ((0 : Int) <= base_2)) (PreH5 : (base_2 < modulus)) (PreH6 : ((0 : Int) <= exponent_2)) (PreH7 : ((0 : Int) <= result)) (PreH8 : (result < modulus)) (PreH9 : (EulerModularPowerProgress base exponent modulus base_2 exponent_2 result)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "base" ) )) # Int |-> (base_2))
  ** ((( &( "exponent" ) )) # Int |-> (exponent_2))
  ** ((( &( "result" ) )) # Int |-> (result))
|--
  “ ((exponent_2 ≠ (INT_MIN)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def modular_power_safety_wit_4 : Prop :=
  forall (base : Int) (exponent : Int) (modulus : Int) (base_2 : Int) (exponent_2 : Int) (result : Int) ,
forall (PreH1 : (exponent_2 > (0 : Int))) (PreH2 : (2 <= modulus)) (PreH3 : (modulus <= 46341)) (PreH4 : ((0 : Int) <= base_2)) (PreH5 : (base_2 < modulus)) (PreH6 : ((0 : Int) <= exponent_2)) (PreH7 : ((0 : Int) <= result)) (PreH8 : (result < modulus)) (PreH9 : (EulerModularPowerProgress base exponent modulus base_2 exponent_2 result)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "base" ) )) # Int |-> (base_2))
  ** ((( &( "exponent" ) )) # Int |-> (exponent_2))
  ** ((( &( "result" ) )) # Int |-> (result))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def modular_power_safety_wit_5 : Prop :=
  forall (base : Int) (exponent : Int) (modulus : Int) (base_2 : Int) (exponent_2 : Int) (result : Int) ,
forall (PreH1 : (exponent_2 > (0 : Int))) (PreH2 : (2 <= modulus)) (PreH3 : (modulus <= 46341)) (PreH4 : ((0 : Int) <= base_2)) (PreH5 : (base_2 < modulus)) (PreH6 : ((0 : Int) <= exponent_2)) (PreH7 : ((0 : Int) <= result)) (PreH8 : (result < modulus)) (PreH9 : (EulerModularPowerProgress base exponent modulus base_2 exponent_2 result)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "base" ) )) # Int |-> (base_2))
  ** ((( &( "exponent" ) )) # Int |-> (exponent_2))
  ** ((( &( "result" ) )) # Int |-> (result))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def modular_power_safety_wit_6 : Prop :=
  forall (base : Int) (exponent : Int) (modulus : Int) (base_2 : Int) (exponent_2 : Int) (result : Int) ,
forall (PreH1 : ((Z.rem exponent_2 2) = 1)) (PreH2 : (exponent_2 > (0 : Int))) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 46341)) (PreH5 : ((0 : Int) <= base_2)) (PreH6 : (base_2 < modulus)) (PreH7 : ((0 : Int) <= exponent_2)) (PreH8 : ((0 : Int) <= result)) (PreH9 : (result < modulus)) (PreH10 : (EulerModularPowerProgress base exponent modulus base_2 exponent_2 result)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "base" ) )) # Int |-> (base_2))
  ** ((( &( "exponent" ) )) # Int |-> (exponent_2))
  ** ((( &( "result" ) )) # Int |-> (result))
|--
  “ (((result * base_2) ≠ (INT_MIN)) ∨ (modulus ≠ (-1))) ” &&
  “ (modulus ≠ (0 : Int)) ”

noncomputable def modular_power_safety_wit_7 : Prop :=
  forall (base : Int) (exponent : Int) (modulus : Int) (base_2 : Int) (exponent_2 : Int) (result : Int) ,
forall (PreH1 : ((Z.rem exponent_2 2) = 1)) (PreH2 : (exponent_2 > (0 : Int))) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 46341)) (PreH5 : ((0 : Int) <= base_2)) (PreH6 : (base_2 < modulus)) (PreH7 : ((0 : Int) <= exponent_2)) (PreH8 : ((0 : Int) <= result)) (PreH9 : (result < modulus)) (PreH10 : (EulerModularPowerProgress base exponent modulus base_2 exponent_2 result)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "base" ) )) # Int |-> (base_2))
  ** ((( &( "exponent" ) )) # Int |-> (exponent_2))
  ** ((( &( "result" ) )) # Int |-> (result))
|--
  “ ((result * base_2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (result * base_2)) ”

noncomputable def modular_power_safety_wit_8 : Prop :=
  forall (base : Int) (exponent : Int) (modulus : Int) (base_2 : Int) (exponent_2 : Int) (result : Int) ,
forall (PreH1 : ((Z.rem exponent_2 2) = 1)) (PreH2 : (exponent_2 > (0 : Int))) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 46341)) (PreH5 : ((0 : Int) <= base_2)) (PreH6 : (base_2 < modulus)) (PreH7 : ((0 : Int) <= exponent_2)) (PreH8 : ((0 : Int) <= result)) (PreH9 : (result < modulus)) (PreH10 : (EulerModularPowerProgress base exponent modulus base_2 exponent_2 result)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "base" ) )) # Int |-> (base_2))
  ** ((( &( "exponent" ) )) # Int |-> (exponent_2))
  ** ((( &( "result" ) )) # Int |-> ((Z.rem (result * base_2) modulus)))
|--
  “ (((base_2 * base_2) ≠ (INT_MIN)) ∨ (modulus ≠ (-1))) ” &&
  “ (modulus ≠ (0 : Int)) ”

noncomputable def modular_power_safety_wit_9 : Prop :=
  forall (base : Int) (exponent : Int) (modulus : Int) (base_2 : Int) (exponent_2 : Int) (result : Int) ,
forall (PreH1 : ((Z.rem exponent_2 2) = 1)) (PreH2 : (exponent_2 > (0 : Int))) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 46341)) (PreH5 : ((0 : Int) <= base_2)) (PreH6 : (base_2 < modulus)) (PreH7 : ((0 : Int) <= exponent_2)) (PreH8 : ((0 : Int) <= result)) (PreH9 : (result < modulus)) (PreH10 : (EulerModularPowerProgress base exponent modulus base_2 exponent_2 result)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "base" ) )) # Int |-> (base_2))
  ** ((( &( "exponent" ) )) # Int |-> (exponent_2))
  ** ((( &( "result" ) )) # Int |-> ((Z.rem (result * base_2) modulus)))
|--
  “ ((base_2 * base_2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (base_2 * base_2)) ”

noncomputable def modular_power_safety_wit_10 : Prop :=
  forall (base : Int) (exponent : Int) (modulus : Int) (base_2 : Int) (exponent_2 : Int) (result : Int) ,
forall (PreH1 : ((Z.rem exponent_2 2) ≠ 1)) (PreH2 : (exponent_2 > (0 : Int))) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 46341)) (PreH5 : ((0 : Int) <= base_2)) (PreH6 : (base_2 < modulus)) (PreH7 : ((0 : Int) <= exponent_2)) (PreH8 : ((0 : Int) <= result)) (PreH9 : (result < modulus)) (PreH10 : (EulerModularPowerProgress base exponent modulus base_2 exponent_2 result)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "base" ) )) # Int |-> (base_2))
  ** ((( &( "exponent" ) )) # Int |-> (exponent_2))
  ** ((( &( "result" ) )) # Int |-> (result))
|--
  “ (((base_2 * base_2) ≠ (INT_MIN)) ∨ (modulus ≠ (-1))) ” &&
  “ (modulus ≠ (0 : Int)) ”

noncomputable def modular_power_safety_wit_11 : Prop :=
  forall (base : Int) (exponent : Int) (modulus : Int) (base_2 : Int) (exponent_2 : Int) (result : Int) ,
forall (PreH1 : ((Z.rem exponent_2 2) ≠ 1)) (PreH2 : (exponent_2 > (0 : Int))) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 46341)) (PreH5 : ((0 : Int) <= base_2)) (PreH6 : (base_2 < modulus)) (PreH7 : ((0 : Int) <= exponent_2)) (PreH8 : ((0 : Int) <= result)) (PreH9 : (result < modulus)) (PreH10 : (EulerModularPowerProgress base exponent modulus base_2 exponent_2 result)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "base" ) )) # Int |-> (base_2))
  ** ((( &( "exponent" ) )) # Int |-> (exponent_2))
  ** ((( &( "result" ) )) # Int |-> (result))
|--
  “ ((base_2 * base_2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (base_2 * base_2)) ”

noncomputable def modular_power_safety_wit_12 : Prop :=
  forall (base : Int) (exponent : Int) (modulus : Int) (base_2 : Int) (exponent_2 : Int) (result : Int) ,
forall (PreH1 : ((Z.rem exponent_2 2) = 1)) (PreH2 : (exponent_2 > (0 : Int))) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 46341)) (PreH5 : ((0 : Int) <= base_2)) (PreH6 : (base_2 < modulus)) (PreH7 : ((0 : Int) <= exponent_2)) (PreH8 : ((0 : Int) <= result)) (PreH9 : (result < modulus)) (PreH10 : (EulerModularPowerProgress base exponent modulus base_2 exponent_2 result)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "base" ) )) # Int |-> ((Z.rem (base_2 * base_2) modulus)))
  ** ((( &( "exponent" ) )) # Int |-> (exponent_2))
  ** ((( &( "result" ) )) # Int |-> ((Z.rem (result * base_2) modulus)))
|--
  “ ((exponent_2 ≠ (INT_MIN)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def modular_power_safety_wit_13 : Prop :=
  forall (base : Int) (exponent : Int) (modulus : Int) (base_2 : Int) (exponent_2 : Int) (result : Int) ,
forall (PreH1 : ((Z.rem exponent_2 2) = 1)) (PreH2 : (exponent_2 > (0 : Int))) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 46341)) (PreH5 : ((0 : Int) <= base_2)) (PreH6 : (base_2 < modulus)) (PreH7 : ((0 : Int) <= exponent_2)) (PreH8 : ((0 : Int) <= result)) (PreH9 : (result < modulus)) (PreH10 : (EulerModularPowerProgress base exponent modulus base_2 exponent_2 result)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "base" ) )) # Int |-> ((Z.rem (base_2 * base_2) modulus)))
  ** ((( &( "exponent" ) )) # Int |-> (exponent_2))
  ** ((( &( "result" ) )) # Int |-> ((Z.rem (result * base_2) modulus)))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def modular_power_safety_wit_14 : Prop :=
  forall (base : Int) (exponent : Int) (modulus : Int) (base_2 : Int) (exponent_2 : Int) (result : Int) ,
forall (PreH1 : ((Z.rem exponent_2 2) ≠ 1)) (PreH2 : (exponent_2 > (0 : Int))) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 46341)) (PreH5 : ((0 : Int) <= base_2)) (PreH6 : (base_2 < modulus)) (PreH7 : ((0 : Int) <= exponent_2)) (PreH8 : ((0 : Int) <= result)) (PreH9 : (result < modulus)) (PreH10 : (EulerModularPowerProgress base exponent modulus base_2 exponent_2 result)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "base" ) )) # Int |-> ((Z.rem (base_2 * base_2) modulus)))
  ** ((( &( "exponent" ) )) # Int |-> (exponent_2))
  ** ((( &( "result" ) )) # Int |-> (result))
|--
  “ ((exponent_2 ≠ (INT_MIN)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def modular_power_safety_wit_15 : Prop :=
  forall (base : Int) (exponent : Int) (modulus : Int) (base_2 : Int) (exponent_2 : Int) (result : Int) ,
forall (PreH1 : ((Z.rem exponent_2 2) ≠ 1)) (PreH2 : (exponent_2 > (0 : Int))) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 46341)) (PreH5 : ((0 : Int) <= base_2)) (PreH6 : (base_2 < modulus)) (PreH7 : ((0 : Int) <= exponent_2)) (PreH8 : ((0 : Int) <= result)) (PreH9 : (result < modulus)) (PreH10 : (EulerModularPowerProgress base exponent modulus base_2 exponent_2 result)) ,
  ((( &( "modulus" ) )) # Int |-> (modulus))
  ** ((( &( "base" ) )) # Int |-> ((Z.rem (base_2 * base_2) modulus)))
  ** ((( &( "exponent" ) )) # Int |-> (exponent_2))
  ** ((( &( "result" ) )) # Int |-> (result))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def modular_power_entail_wit_1 : Prop :=
  (
forall (base : Int) (exponent : Int) (modulus : Int) ,
forall (PreH1 : ((0 : Int) <= base)) (PreH2 : (base < modulus)) (PreH3 : ((0 : Int) <= exponent)) (PreH4 : (2 <= modulus)) (PreH5 : (modulus <= 46341)) ,
  TT && emp 
|--
  “ (2 <= modulus) ” &&
  “ (modulus <= 46341) ” &&
  “ ((0 : Int) <= base) ” &&
  “ (base < modulus) ” &&
  “ ((0 : Int) <= exponent) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (1 < modulus) ” &&
  “ (EulerModularPowerProgress base exponent modulus base exponent 1) ”
  &&  emp
) ∨
(
forall (base : Int) (exponent : Int) (modulus : Int) ,
forall (PreH1 : ((0 : Int) <= base)) (PreH2 : (base < modulus)) (PreH3 : ((0 : Int) <= exponent)) (PreH4 : (2 <= modulus)) (PreH5 : (modulus <= 46341)) ,
  TT && emp 
|--
  “ (EulerModularPowerProgress base exponent modulus base exponent 1) ”
  &&  emp
)

noncomputable def modular_power_entail_wit_1_split_goal_1 : Prop :=
  forall (base : Int) (exponent : Int) (modulus : Int) ,
forall (PreH1 : ((0 : Int) <= base)) (PreH2 : (base < modulus)) (PreH3 : ((0 : Int) <= exponent)) (PreH4 : (2 <= modulus)) (PreH5 : (modulus <= 46341)) ,
  (EulerModularPowerProgress base exponent modulus base exponent 1)

noncomputable def modular_power_entail_wit_2_1 : Prop :=
  (
forall (base : Int) (exponent : Int) (modulus : Int) (base_2 : Int) (exponent_2 : Int) (result : Int) ,
forall (PreH1 : ((Z.rem exponent_2 2) = 1)) (PreH2 : (exponent_2 > (0 : Int))) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 46341)) (PreH5 : ((0 : Int) <= base_2)) (PreH6 : (base_2 < modulus)) (PreH7 : ((0 : Int) <= exponent_2)) (PreH8 : ((0 : Int) <= result)) (PreH9 : (result < modulus)) (PreH10 : (EulerModularPowerProgress base exponent modulus base_2 exponent_2 result)) ,
  TT && emp 
|--
  “ (2 <= modulus) ” &&
  “ (modulus <= 46341) ” &&
  “ ((0 : Int) <= (Z.rem (base_2 * base_2) modulus)) ” &&
  “ ((Z.rem (base_2 * base_2) modulus) < modulus) ” &&
  “ ((0 : Int) <= (Z.quot exponent_2 2)) ” &&
  “ ((0 : Int) <= (Z.rem (result * base_2) modulus)) ” &&
  “ ((Z.rem (result * base_2) modulus) < modulus) ” &&
  “ (EulerModularPowerProgress base exponent modulus (Z.rem (base_2 * base_2) modulus) (Z.quot exponent_2 2) (Z.rem (result * base_2) modulus)) ”
  &&  emp
) ∨
(
forall (base : Int) (exponent : Int) (modulus : Int) (base_2 : Int) (exponent_2 : Int) (result : Int) ,
forall (PreH1 : ((Z.rem exponent_2 2) = 1)) (PreH2 : (exponent_2 > (0 : Int))) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 46341)) (PreH5 : ((0 : Int) <= base_2)) (PreH6 : (base_2 < modulus)) (PreH7 : ((0 : Int) <= exponent_2)) (PreH8 : ((0 : Int) <= result)) (PreH9 : (result < modulus)) (PreH10 : (EulerModularPowerProgress base exponent modulus base_2 exponent_2 result)) ,
  TT && emp 
|--
  “ (EulerModularPowerProgress base exponent modulus (Z.rem (base_2 * base_2) modulus) (Z.quot exponent_2 2) (Z.rem (result * base_2) modulus)) ” &&
  “ ((Z.rem (result * base_2) modulus) < modulus) ” &&
  “ ((0 : Int) <= (Z.rem (result * base_2) modulus)) ” &&
  “ ((0 : Int) <= (Z.quot exponent_2 2)) ” &&
  “ ((Z.rem (base_2 * base_2) modulus) < modulus) ” &&
  “ ((0 : Int) <= (Z.rem (base_2 * base_2) modulus)) ”
  &&  emp
)

noncomputable def modular_power_entail_wit_2_1_split_goal_1 : Prop :=
  forall (base : Int) (exponent : Int) (modulus : Int) (base_2 : Int) (exponent_2 : Int) (result : Int) ,
forall (PreH1 : ((Z.rem exponent_2 2) = 1)) (PreH2 : (exponent_2 > (0 : Int))) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 46341)) (PreH5 : ((0 : Int) <= base_2)) (PreH6 : (base_2 < modulus)) (PreH7 : ((0 : Int) <= exponent_2)) (PreH8 : ((0 : Int) <= result)) (PreH9 : (result < modulus)) (PreH10 : (EulerModularPowerProgress base exponent modulus base_2 exponent_2 result)) ,
  (EulerModularPowerProgress base exponent modulus (Z.rem (base_2 * base_2) modulus) (Z.quot exponent_2 2) (Z.rem (result * base_2) modulus))

noncomputable def modular_power_entail_wit_2_1_split_goal_2 : Prop :=
  forall (base : Int) (exponent : Int) (modulus : Int) (base_2 : Int) (exponent_2 : Int) (result : Int) ,
forall (PreH1 : ((Z.rem exponent_2 2) = 1)) (PreH2 : (exponent_2 > (0 : Int))) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 46341)) (PreH5 : ((0 : Int) <= base_2)) (PreH6 : (base_2 < modulus)) (PreH7 : ((0 : Int) <= exponent_2)) (PreH8 : ((0 : Int) <= result)) (PreH9 : (result < modulus)) (PreH10 : (EulerModularPowerProgress base exponent modulus base_2 exponent_2 result)) ,
  ((Z.rem (result * base_2) modulus) < modulus)

noncomputable def modular_power_entail_wit_2_1_split_goal_3 : Prop :=
  forall (base : Int) (exponent : Int) (modulus : Int) (base_2 : Int) (exponent_2 : Int) (result : Int) ,
forall (PreH1 : ((Z.rem exponent_2 2) = 1)) (PreH2 : (exponent_2 > (0 : Int))) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 46341)) (PreH5 : ((0 : Int) <= base_2)) (PreH6 : (base_2 < modulus)) (PreH7 : ((0 : Int) <= exponent_2)) (PreH8 : ((0 : Int) <= result)) (PreH9 : (result < modulus)) (PreH10 : (EulerModularPowerProgress base exponent modulus base_2 exponent_2 result)) ,
  ((0 : Int) <= (Z.rem (result * base_2) modulus))

noncomputable def modular_power_entail_wit_2_1_split_goal_4 : Prop :=
  forall (base : Int) (exponent : Int) (modulus : Int) (base_2 : Int) (exponent_2 : Int) (result : Int) ,
forall (PreH1 : ((Z.rem exponent_2 2) = 1)) (PreH2 : (exponent_2 > (0 : Int))) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 46341)) (PreH5 : ((0 : Int) <= base_2)) (PreH6 : (base_2 < modulus)) (PreH7 : ((0 : Int) <= exponent_2)) (PreH8 : ((0 : Int) <= result)) (PreH9 : (result < modulus)) (PreH10 : (EulerModularPowerProgress base exponent modulus base_2 exponent_2 result)) ,
  ((0 : Int) <= (Z.quot exponent_2 2))

noncomputable def modular_power_entail_wit_2_1_split_goal_5 : Prop :=
  forall (base : Int) (exponent : Int) (modulus : Int) (base_2 : Int) (exponent_2 : Int) (result : Int) ,
forall (PreH1 : ((Z.rem exponent_2 2) = 1)) (PreH2 : (exponent_2 > (0 : Int))) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 46341)) (PreH5 : ((0 : Int) <= base_2)) (PreH6 : (base_2 < modulus)) (PreH7 : ((0 : Int) <= exponent_2)) (PreH8 : ((0 : Int) <= result)) (PreH9 : (result < modulus)) (PreH10 : (EulerModularPowerProgress base exponent modulus base_2 exponent_2 result)) ,
  ((Z.rem (base_2 * base_2) modulus) < modulus)

noncomputable def modular_power_entail_wit_2_1_split_goal_6 : Prop :=
  forall (base : Int) (exponent : Int) (modulus : Int) (base_2 : Int) (exponent_2 : Int) (result : Int) ,
forall (PreH1 : ((Z.rem exponent_2 2) = 1)) (PreH2 : (exponent_2 > (0 : Int))) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 46341)) (PreH5 : ((0 : Int) <= base_2)) (PreH6 : (base_2 < modulus)) (PreH7 : ((0 : Int) <= exponent_2)) (PreH8 : ((0 : Int) <= result)) (PreH9 : (result < modulus)) (PreH10 : (EulerModularPowerProgress base exponent modulus base_2 exponent_2 result)) ,
  ((0 : Int) <= (Z.rem (base_2 * base_2) modulus))

noncomputable def modular_power_entail_wit_2_2 : Prop :=
  (
forall (base : Int) (exponent : Int) (modulus : Int) (base_2 : Int) (exponent_2 : Int) (result : Int) ,
forall (PreH1 : ((Z.rem exponent_2 2) ≠ 1)) (PreH2 : (exponent_2 > (0 : Int))) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 46341)) (PreH5 : ((0 : Int) <= base_2)) (PreH6 : (base_2 < modulus)) (PreH7 : ((0 : Int) <= exponent_2)) (PreH8 : ((0 : Int) <= result)) (PreH9 : (result < modulus)) (PreH10 : (EulerModularPowerProgress base exponent modulus base_2 exponent_2 result)) ,
  TT && emp 
|--
  “ (2 <= modulus) ” &&
  “ (modulus <= 46341) ” &&
  “ ((0 : Int) <= (Z.rem (base_2 * base_2) modulus)) ” &&
  “ ((Z.rem (base_2 * base_2) modulus) < modulus) ” &&
  “ ((0 : Int) <= (Z.quot exponent_2 2)) ” &&
  “ ((0 : Int) <= result) ” &&
  “ (result < modulus) ” &&
  “ (EulerModularPowerProgress base exponent modulus (Z.rem (base_2 * base_2) modulus) (Z.quot exponent_2 2) result) ”
  &&  emp
) ∨
(
forall (base : Int) (exponent : Int) (modulus : Int) (base_2 : Int) (exponent_2 : Int) (result : Int) ,
forall (PreH1 : ((Z.rem exponent_2 2) ≠ 1)) (PreH2 : (exponent_2 > (0 : Int))) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 46341)) (PreH5 : ((0 : Int) <= base_2)) (PreH6 : (base_2 < modulus)) (PreH7 : ((0 : Int) <= exponent_2)) (PreH8 : ((0 : Int) <= result)) (PreH9 : (result < modulus)) (PreH10 : (EulerModularPowerProgress base exponent modulus base_2 exponent_2 result)) ,
  TT && emp 
|--
  “ (EulerModularPowerProgress base exponent modulus (Z.rem (base_2 * base_2) modulus) (Z.quot exponent_2 2) result) ” &&
  “ ((0 : Int) <= (Z.quot exponent_2 2)) ” &&
  “ ((Z.rem (base_2 * base_2) modulus) < modulus) ” &&
  “ ((0 : Int) <= (Z.rem (base_2 * base_2) modulus)) ”
  &&  emp
)

noncomputable def modular_power_entail_wit_2_2_split_goal_1 : Prop :=
  forall (base : Int) (exponent : Int) (modulus : Int) (base_2 : Int) (exponent_2 : Int) (result : Int) ,
forall (PreH1 : ((Z.rem exponent_2 2) ≠ 1)) (PreH2 : (exponent_2 > (0 : Int))) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 46341)) (PreH5 : ((0 : Int) <= base_2)) (PreH6 : (base_2 < modulus)) (PreH7 : ((0 : Int) <= exponent_2)) (PreH8 : ((0 : Int) <= result)) (PreH9 : (result < modulus)) (PreH10 : (EulerModularPowerProgress base exponent modulus base_2 exponent_2 result)) ,
  (EulerModularPowerProgress base exponent modulus (Z.rem (base_2 * base_2) modulus) (Z.quot exponent_2 2) result)

noncomputable def modular_power_entail_wit_2_2_split_goal_2 : Prop :=
  forall (base : Int) (exponent : Int) (modulus : Int) (base_2 : Int) (exponent_2 : Int) (result : Int) ,
forall (PreH1 : ((Z.rem exponent_2 2) ≠ 1)) (PreH2 : (exponent_2 > (0 : Int))) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 46341)) (PreH5 : ((0 : Int) <= base_2)) (PreH6 : (base_2 < modulus)) (PreH7 : ((0 : Int) <= exponent_2)) (PreH8 : ((0 : Int) <= result)) (PreH9 : (result < modulus)) (PreH10 : (EulerModularPowerProgress base exponent modulus base_2 exponent_2 result)) ,
  ((0 : Int) <= (Z.quot exponent_2 2))

noncomputable def modular_power_entail_wit_2_2_split_goal_3 : Prop :=
  forall (base : Int) (exponent : Int) (modulus : Int) (base_2 : Int) (exponent_2 : Int) (result : Int) ,
forall (PreH1 : ((Z.rem exponent_2 2) ≠ 1)) (PreH2 : (exponent_2 > (0 : Int))) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 46341)) (PreH5 : ((0 : Int) <= base_2)) (PreH6 : (base_2 < modulus)) (PreH7 : ((0 : Int) <= exponent_2)) (PreH8 : ((0 : Int) <= result)) (PreH9 : (result < modulus)) (PreH10 : (EulerModularPowerProgress base exponent modulus base_2 exponent_2 result)) ,
  ((Z.rem (base_2 * base_2) modulus) < modulus)

noncomputable def modular_power_entail_wit_2_2_split_goal_4 : Prop :=
  forall (base : Int) (exponent : Int) (modulus : Int) (base_2 : Int) (exponent_2 : Int) (result : Int) ,
forall (PreH1 : ((Z.rem exponent_2 2) ≠ 1)) (PreH2 : (exponent_2 > (0 : Int))) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 46341)) (PreH5 : ((0 : Int) <= base_2)) (PreH6 : (base_2 < modulus)) (PreH7 : ((0 : Int) <= exponent_2)) (PreH8 : ((0 : Int) <= result)) (PreH9 : (result < modulus)) (PreH10 : (EulerModularPowerProgress base exponent modulus base_2 exponent_2 result)) ,
  ((0 : Int) <= (Z.rem (base_2 * base_2) modulus))

noncomputable def modular_power_return_wit_1 : Prop :=
  (
forall (base : Int) (exponent : Int) (modulus : Int) (base_2 : Int) (exponent_2 : Int) (result : Int) ,
forall (PreH1 : (exponent_2 <= (0 : Int))) (PreH2 : (2 <= modulus)) (PreH3 : (modulus <= 46341)) (PreH4 : ((0 : Int) <= base_2)) (PreH5 : (base_2 < modulus)) (PreH6 : ((0 : Int) <= exponent_2)) (PreH7 : ((0 : Int) <= result)) (PreH8 : (result < modulus)) (PreH9 : (EulerModularPowerProgress base exponent modulus base_2 exponent_2 result)) ,
  TT && emp 
|--
  “ ((0 : Int) <= result) ” &&
  “ (result < modulus) ” &&
  “ (ModularPower base exponent modulus result) ”
  &&  emp
) ∨
(
forall (base : Int) (exponent : Int) (modulus : Int) (base_2 : Int) (exponent_2 : Int) (result : Int) ,
forall (PreH1 : (exponent_2 <= (0 : Int))) (PreH2 : (2 <= modulus)) (PreH3 : (modulus <= 46341)) (PreH4 : ((0 : Int) <= base_2)) (PreH5 : (base_2 < modulus)) (PreH6 : ((0 : Int) <= exponent_2)) (PreH7 : ((0 : Int) <= result)) (PreH8 : (result < modulus)) (PreH9 : (EulerModularPowerProgress base exponent modulus base_2 exponent_2 result)) ,
  TT && emp 
|--
  “ (ModularPower base exponent modulus result) ”
  &&  emp
)

noncomputable def modular_power_return_wit_1_split_goal_1 : Prop :=
  forall (base : Int) (exponent : Int) (modulus : Int) (base_2 : Int) (exponent_2 : Int) (result : Int) ,
forall (PreH1 : (exponent_2 <= (0 : Int))) (PreH2 : (2 <= modulus)) (PreH3 : (modulus <= 46341)) (PreH4 : ((0 : Int) <= base_2)) (PreH5 : (base_2 < modulus)) (PreH6 : ((0 : Int) <= exponent_2)) (PreH7 : ((0 : Int) <= result)) (PreH8 : (result < modulus)) (PreH9 : (EulerModularPowerProgress base exponent modulus base_2 exponent_2 result)) ,
  (ModularPower base exponent modulus result)

noncomputable def euler_theorem_inverse_safety_wit_1 : Prop :=
  forall (value : Int) (modulus : Int) (retval : Int) ,
forall (PreH1 : (1 <= retval)) (PreH2 : (retval <= modulus)) (PreH3 : (EulerPhi modulus retval)) (PreH4 : ((0 : Int) < value)) (PreH5 : (value < modulus)) (PreH6 : (2 <= modulus)) (PreH7 : (modulus <= 46341)) (PreH8 : ((Zgcd (value) (modulus)) = 1)) ,
  ((( &( "exponent" ) )) # Int |->_)
  ** ((( &( "value" ) )) # Int |-> (value))
  ** ((( &( "modulus" ) )) # Int |-> (modulus))
|--
  “ ((retval - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (retval - 1)) ”

noncomputable def euler_theorem_inverse_safety_wit_2 : Prop :=
  forall (value : Int) (modulus : Int) (retval : Int) ,
forall (PreH1 : (1 <= retval)) (PreH2 : (retval <= modulus)) (PreH3 : (EulerPhi modulus retval)) (PreH4 : ((0 : Int) < value)) (PreH5 : (value < modulus)) (PreH6 : (2 <= modulus)) (PreH7 : (modulus <= 46341)) (PreH8 : ((Zgcd (value) (modulus)) = 1)) ,
  ((( &( "exponent" ) )) # Int |->_)
  ** ((( &( "value" ) )) # Int |-> (value))
  ** ((( &( "modulus" ) )) # Int |-> (modulus))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def euler_theorem_inverse_return_wit_1 : Prop :=
  (
forall (value : Int) (modulus : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= retval_2)) (PreH2 : (retval_2 < modulus)) (PreH3 : (ModularPower value (retval - 1) modulus retval_2)) (PreH4 : (1 <= retval)) (PreH5 : (retval <= modulus)) (PreH6 : (EulerPhi modulus retval)) (PreH7 : ((0 : Int) < value)) (PreH8 : (value < modulus)) (PreH9 : (2 <= modulus)) (PreH10 : (modulus <= 46341)) (PreH11 : ((Zgcd (value) (modulus)) = 1)) ,
  TT && emp 
|--
  “ ((0 : Int) <= retval_2) ” &&
  “ (retval_2 < modulus) ” &&
  “ (EulerTheoremInverse value modulus retval_2) ”
  &&  emp
) ∨
(
forall (value : Int) (modulus : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= retval_2)) (PreH2 : (retval_2 < modulus)) (PreH3 : (ModularPower value (retval - 1) modulus retval_2)) (PreH4 : (1 <= retval)) (PreH5 : (retval <= modulus)) (PreH6 : (EulerPhi modulus retval)) (PreH7 : ((0 : Int) < value)) (PreH8 : (value < modulus)) (PreH9 : (2 <= modulus)) (PreH10 : (modulus <= 46341)) (PreH11 : ((Zgcd (value) (modulus)) = 1)) ,
  TT && emp 
|--
  “ (EulerTheoremInverse value modulus retval_2) ”
  &&  emp
)

noncomputable def euler_theorem_inverse_return_wit_1_split_goal_1 : Prop :=
  forall (value : Int) (modulus : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= retval_2)) (PreH2 : (retval_2 < modulus)) (PreH3 : (ModularPower value (retval - 1) modulus retval_2)) (PreH4 : (1 <= retval)) (PreH5 : (retval <= modulus)) (PreH6 : (EulerPhi modulus retval)) (PreH7 : ((0 : Int) < value)) (PreH8 : (value < modulus)) (PreH9 : (2 <= modulus)) (PreH10 : (modulus <= 46341)) (PreH11 : ((Zgcd (value) (modulus)) = 1)) ,
  (EulerTheoremInverse value modulus retval_2)

noncomputable def euler_theorem_inverse_partial_solve_wit_1 : Prop :=
  forall (value : Int) (modulus : Int) ,
forall (PreH1 : ((0 : Int) < value)) (PreH2 : (value < modulus)) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 46341)) (PreH5 : ((Zgcd (value) (modulus)) = 1)) ,
  TT && emp 
|--
  “ (2 <= modulus) ” &&
  “ (modulus <= 46341) ” &&
  “ ((0 : Int) < value) ” &&
  “ (value < modulus) ” &&
  “ (2 <= modulus) ” &&
  “ (modulus <= 46341) ” &&
  “ ((Zgcd (value) (modulus)) = 1) ”
  &&  emp

noncomputable def euler_theorem_inverse_partial_solve_wit_2 : Prop :=
  forall (value : Int) (modulus : Int) (retval : Int) ,
forall (PreH1 : (1 <= retval)) (PreH2 : (retval <= modulus)) (PreH3 : (EulerPhi modulus retval)) (PreH4 : ((0 : Int) < value)) (PreH5 : (value < modulus)) (PreH6 : (2 <= modulus)) (PreH7 : (modulus <= 46341)) (PreH8 : ((Zgcd (value) (modulus)) = 1)) ,
  TT && emp 
|--
  “ ((0 : Int) <= value) ” &&
  “ (value < modulus) ” &&
  “ ((0 : Int) <= (retval - 1)) ” &&
  “ (2 <= modulus) ” &&
  “ (modulus <= 46341) ” &&
  “ (1 <= retval) ” &&
  “ (retval <= modulus) ” &&
  “ (EulerPhi modulus retval) ” &&
  “ ((0 : Int) < value) ” &&
  “ (value < modulus) ” &&
  “ (2 <= modulus) ” &&
  “ (modulus <= 46341) ” &&
  “ ((Zgcd (value) (modulus)) = 1) ”
  &&  emp


structure VC_Correct : Type where
  proof_of_euler_phi_safety_wit_1 : euler_phi_safety_wit_1
  proof_of_euler_phi_safety_wit_2 : euler_phi_safety_wit_2
  proof_of_euler_phi_safety_wit_3 : euler_phi_safety_wit_3
  proof_of_euler_phi_safety_wit_4 : euler_phi_safety_wit_4
  proof_of_euler_phi_safety_wit_5 : euler_phi_safety_wit_5
  proof_of_euler_phi_safety_wit_6 : euler_phi_safety_wit_6
  proof_of_euler_phi_safety_wit_7 : euler_phi_safety_wit_7
  proof_of_euler_phi_safety_wit_9 : euler_phi_safety_wit_9
  proof_of_euler_phi_safety_wit_10 : euler_phi_safety_wit_10
  proof_of_euler_phi_safety_wit_11 : euler_phi_safety_wit_11
  proof_of_euler_phi_safety_wit_12 : euler_phi_safety_wit_12
  proof_of_euler_phi_safety_wit_13 : euler_phi_safety_wit_13
  proof_of_euler_phi_safety_wit_14 : euler_phi_safety_wit_14
  proof_of_euler_phi_safety_wit_15 : euler_phi_safety_wit_15
  proof_of_euler_phi_safety_wit_16 : euler_phi_safety_wit_16
  proof_of_euler_phi_safety_wit_17 : euler_phi_safety_wit_17
  proof_of_euler_phi_safety_wit_18 : euler_phi_safety_wit_18
  proof_of_euler_phi_safety_wit_19 : euler_phi_safety_wit_19
  proof_of_euler_phi_safety_wit_20 : euler_phi_safety_wit_20
  proof_of_euler_phi_safety_wit_21 : euler_phi_safety_wit_21
  proof_of_euler_phi_safety_wit_22 : euler_phi_safety_wit_22
  proof_of_modular_power_safety_wit_1 : modular_power_safety_wit_1
  proof_of_modular_power_safety_wit_2 : modular_power_safety_wit_2
  proof_of_modular_power_safety_wit_3 : modular_power_safety_wit_3
  proof_of_modular_power_safety_wit_4 : modular_power_safety_wit_4
  proof_of_modular_power_safety_wit_5 : modular_power_safety_wit_5
  proof_of_modular_power_safety_wit_6 : modular_power_safety_wit_6
  proof_of_modular_power_safety_wit_7 : modular_power_safety_wit_7
  proof_of_modular_power_safety_wit_8 : modular_power_safety_wit_8
  proof_of_modular_power_safety_wit_9 : modular_power_safety_wit_9
  proof_of_modular_power_safety_wit_10 : modular_power_safety_wit_10
  proof_of_modular_power_safety_wit_11 : modular_power_safety_wit_11
  proof_of_modular_power_safety_wit_12 : modular_power_safety_wit_12
  proof_of_modular_power_safety_wit_13 : modular_power_safety_wit_13
  proof_of_modular_power_safety_wit_14 : modular_power_safety_wit_14
  proof_of_modular_power_safety_wit_15 : modular_power_safety_wit_15
  proof_of_euler_theorem_inverse_safety_wit_1 : euler_theorem_inverse_safety_wit_1
  proof_of_euler_theorem_inverse_safety_wit_2 : euler_theorem_inverse_safety_wit_2
  proof_of_euler_theorem_inverse_partial_solve_wit_1 : euler_theorem_inverse_partial_solve_wit_1
  proof_of_euler_theorem_inverse_partial_solve_wit_2 : euler_theorem_inverse_partial_solve_wit_2
  proof_of_euler_phi_safety_wit_8 : euler_phi_safety_wit_8
  proof_of_euler_phi_entail_wit_1 : euler_phi_entail_wit_1
  proof_of_euler_phi_entail_wit_2 : euler_phi_entail_wit_2
  proof_of_euler_phi_entail_wit_3 : euler_phi_entail_wit_3
  proof_of_euler_phi_entail_wit_4_1 : euler_phi_entail_wit_4_1
  proof_of_euler_phi_entail_wit_4_2 : euler_phi_entail_wit_4_2
  proof_of_euler_phi_entail_wit_5 : euler_phi_entail_wit_5
  proof_of_euler_phi_return_wit_1 : euler_phi_return_wit_1
  proof_of_euler_phi_return_wit_2 : euler_phi_return_wit_2
  proof_of_euler_phi_return_wit_3 : euler_phi_return_wit_3
  proof_of_modular_power_entail_wit_1 : modular_power_entail_wit_1
  proof_of_modular_power_entail_wit_2_1 : modular_power_entail_wit_2_1
  proof_of_modular_power_entail_wit_2_2 : modular_power_entail_wit_2_2
  proof_of_modular_power_return_wit_1 : modular_power_return_wit_1
  proof_of_euler_theorem_inverse_return_wit_1 : euler_theorem_inverse_return_wit_1

end SimpleC.EE.LLM_bench.Algorithms.euler_theorem_inverse.euler_theorem_inverse_goal
