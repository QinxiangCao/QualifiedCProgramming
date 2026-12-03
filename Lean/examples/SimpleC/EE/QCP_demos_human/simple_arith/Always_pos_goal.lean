import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.QCP_demos_LLM.simple_arith.Apos_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_human.simple_arith.Always_pos_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes
open SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.QCP_demos_LLM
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

noncomputable def Always_positive_simple_safety_wit_1 : Prop :=
  forall (a : Int) (b : Int) (c : Int) ,
forall (PreH1 : (INT_MIN < a)) (PreH2 : (a <= INT_MAX)) (PreH3 : (INT_MIN < b)) (PreH4 : (b <= INT_MAX)) (PreH5 : (INT_MIN < c)) (PreH6 : (c <= INT_MAX)) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def Always_positive_simple_safety_wit_2 : Prop :=
  forall (a : Int) (b : Int) (c : Int) ,
forall (PreH1 : (a = (0 : Int))) (PreH2 : (INT_MIN < a)) (PreH3 : (a <= INT_MAX)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : (INT_MIN < c)) (PreH7 : (c <= INT_MAX)) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def Always_positive_simple_safety_wit_3 : Prop :=
  forall (a : Int) (b : Int) (c : Int) ,
forall (PreH1 : (a ≠ (0 : Int))) (PreH2 : (INT_MIN < a)) (PreH3 : (a <= INT_MAX)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : (INT_MIN < c)) (PreH7 : (c <= INT_MAX)) ,
  ((( &( "delta2" ) )) # Int64 |->_)
  ** ((( &( "delta1" ) )) # Int64 |->_)
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
|--
  “ (((b * b) ≠ (-9223372036854775808)) ∨ (4 ≠ (-1))) ” &&
  “ (4 ≠ (0 : Int)) ”

noncomputable def Always_positive_simple_safety_wit_4 : Prop :=
  forall (a : Int) (b : Int) (c : Int) ,
forall (PreH1 : (a ≠ (0 : Int))) (PreH2 : (INT_MIN < a)) (PreH3 : (a <= INT_MAX)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : (INT_MIN < c)) (PreH7 : (c <= INT_MAX)) ,
  ((( &( "delta2" ) )) # Int64 |->_)
  ** ((( &( "delta1" ) )) # Int64 |->_)
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
|--
  “ ((b * b) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (b * b)) ”

noncomputable def Always_positive_simple_safety_wit_5 : Prop :=
  forall (a : Int) (b : Int) (c : Int) ,
forall (PreH1 : (a ≠ (0 : Int))) (PreH2 : (INT_MIN < a)) (PreH3 : (a <= INT_MAX)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : (INT_MIN < c)) (PreH7 : (c <= INT_MAX)) ,
  ((( &( "delta2" ) )) # Int64 |->_)
  ** ((( &( "delta1" ) )) # Int64 |->_)
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
|--
  “ (4 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 4) ”

noncomputable def Always_positive_simple_safety_wit_6 : Prop :=
  forall (a : Int) (b : Int) (c : Int) ,
forall (PreH1 : (a ≠ (0 : Int))) (PreH2 : (INT_MIN < a)) (PreH3 : (a <= INT_MAX)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : (INT_MIN < c)) (PreH7 : (c <= INT_MAX)) ,
  ((( &( "delta2" ) )) # Int64 |->_)
  ** ((( &( "delta1" ) )) # Int64 |-> ((Z.quot (b * b) 4)))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
|--
  “ ((a * c) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (a * c)) ”

noncomputable def Always_positive_simple_safety_wit_7 : Prop :=
  forall (a : Int) (b : Int) (c : Int) ,
forall (PreH1 : ((Z.quot (b * b) 4) >= (a * c))) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (INT_MIN < a)) (PreH4 : (a <= INT_MAX)) (PreH5 : (INT_MIN < b)) (PreH6 : (b <= INT_MAX)) (PreH7 : (INT_MIN < c)) (PreH8 : (c <= INT_MAX)) ,
  ((( &( "delta2" ) )) # Int64 |-> ((a * c)))
  ** ((( &( "delta1" ) )) # Int64 |-> ((Z.quot (b * b) 4)))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def Always_positive_simple_safety_wit_8 : Prop :=
  forall (a : Int) (b : Int) (c : Int) ,
forall (PreH1 : ((Z.quot (b * b) 4) < (a * c))) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (INT_MIN < a)) (PreH4 : (a <= INT_MAX)) (PreH5 : (INT_MIN < b)) (PreH6 : (b <= INT_MAX)) (PreH7 : (INT_MIN < c)) (PreH8 : (c <= INT_MAX)) ,
  ((( &( "delta2" ) )) # Int64 |-> ((a * c)))
  ** ((( &( "delta1" ) )) # Int64 |-> ((Z.quot (b * b) 4)))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def Always_positive_simple_safety_wit_9 : Prop :=
  forall (a : Int) (b : Int) (c : Int) ,
forall (PreH1 : (a > (0 : Int))) (PreH2 : ((Z.quot (b * b) 4) < (a * c))) (PreH3 : (a ≠ (0 : Int))) (PreH4 : (INT_MIN < a)) (PreH5 : (a <= INT_MAX)) (PreH6 : (INT_MIN < b)) (PreH7 : (b <= INT_MAX)) (PreH8 : (INT_MIN < c)) (PreH9 : (c <= INT_MAX)) ,
  ((( &( "delta2" ) )) # Int64 |-> ((a * c)))
  ** ((( &( "delta1" ) )) # Int64 |-> ((Z.quot (b * b) 4)))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def Always_positive_simple_safety_wit_10 : Prop :=
  forall (a : Int) (b : Int) (c : Int) ,
forall (PreH1 : (a <= (0 : Int))) (PreH2 : ((Z.quot (b * b) 4) < (a * c))) (PreH3 : (a ≠ (0 : Int))) (PreH4 : (INT_MIN < a)) (PreH5 : (a <= INT_MAX)) (PreH6 : (INT_MIN < b)) (PreH7 : (b <= INT_MAX)) (PreH8 : (INT_MIN < c)) (PreH9 : (c <= INT_MAX)) ,
  ((( &( "delta2" ) )) # Int64 |-> ((a * c)))
  ** ((( &( "delta1" ) )) # Int64 |-> ((Z.quot (b * b) 4)))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def Always_positive_simple_return_wit_1 : Prop :=
  (
forall (a : Int) (b : Int) (c : Int) ,
forall (PreH1 : (a <= (0 : Int))) (PreH2 : ((Z.quot (b * b) 4) < (a * c))) (PreH3 : (a ≠ (0 : Int))) (PreH4 : (INT_MIN < a)) (PreH5 : (a <= INT_MAX)) (PreH6 : (INT_MIN < b)) (PreH7 : (b <= INT_MAX)) (PreH8 : (INT_MIN < c)) (PreH9 : (c <= INT_MAX)) ,
  TT && emp 
|--
  “ ((0 : Int) = (Always_pos (a) (b) (c))) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) (c : Int) ,
forall (PreH1 : (a <= (0 : Int))) (PreH2 : ((Z.quot (b * b) 4) < (a * c))) (PreH3 : (a ≠ (0 : Int))) (PreH4 : (INT_MIN < a)) (PreH5 : (a <= INT_MAX)) (PreH6 : (INT_MIN < b)) (PreH7 : (b <= INT_MAX)) (PreH8 : (INT_MIN < c)) (PreH9 : (c <= INT_MAX)) ,
  TT && emp 
|--
  “ ((0 : Int) = (Always_pos (a) (b) (c))) ”
  &&  emp
)

noncomputable def Always_positive_simple_return_wit_1_split_goal_1 : Prop :=
  forall (a : Int) (b : Int) (c : Int) ,
forall (PreH1 : (a <= (0 : Int))) (PreH2 : ((Z.quot (b * b) 4) < (a * c))) (PreH3 : (a ≠ (0 : Int))) (PreH4 : (INT_MIN < a)) (PreH5 : (a <= INT_MAX)) (PreH6 : (INT_MIN < b)) (PreH7 : (b <= INT_MAX)) (PreH8 : (INT_MIN < c)) (PreH9 : (c <= INT_MAX)) ,
  ((0 : Int) = (Always_pos (a) (b) (c)))

noncomputable def Always_positive_simple_return_wit_2 : Prop :=
  (
forall (a : Int) (b : Int) (c : Int) ,
forall (PreH1 : (a > (0 : Int))) (PreH2 : ((Z.quot (b * b) 4) < (a * c))) (PreH3 : (a ≠ (0 : Int))) (PreH4 : (INT_MIN < a)) (PreH5 : (a <= INT_MAX)) (PreH6 : (INT_MIN < b)) (PreH7 : (b <= INT_MAX)) (PreH8 : (INT_MIN < c)) (PreH9 : (c <= INT_MAX)) ,
  TT && emp 
|--
  “ (1 = (Always_pos (a) (b) (c))) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) (c : Int) ,
forall (PreH1 : (a > (0 : Int))) (PreH2 : ((Z.quot (b * b) 4) < (a * c))) (PreH3 : (a ≠ (0 : Int))) (PreH4 : (INT_MIN < a)) (PreH5 : (a <= INT_MAX)) (PreH6 : (INT_MIN < b)) (PreH7 : (b <= INT_MAX)) (PreH8 : (INT_MIN < c)) (PreH9 : (c <= INT_MAX)) ,
  TT && emp 
|--
  “ (1 = (Always_pos (a) (b) (c))) ”
  &&  emp
)

noncomputable def Always_positive_simple_return_wit_2_split_goal_1 : Prop :=
  forall (a : Int) (b : Int) (c : Int) ,
forall (PreH1 : (a > (0 : Int))) (PreH2 : ((Z.quot (b * b) 4) < (a * c))) (PreH3 : (a ≠ (0 : Int))) (PreH4 : (INT_MIN < a)) (PreH5 : (a <= INT_MAX)) (PreH6 : (INT_MIN < b)) (PreH7 : (b <= INT_MAX)) (PreH8 : (INT_MIN < c)) (PreH9 : (c <= INT_MAX)) ,
  (1 = (Always_pos (a) (b) (c)))

noncomputable def Always_positive_simple_return_wit_3 : Prop :=
  (
forall (a : Int) (b : Int) (c : Int) ,
forall (PreH1 : ((Z.quot (b * b) 4) >= (a * c))) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (INT_MIN < a)) (PreH4 : (a <= INT_MAX)) (PreH5 : (INT_MIN < b)) (PreH6 : (b <= INT_MAX)) (PreH7 : (INT_MIN < c)) (PreH8 : (c <= INT_MAX)) ,
  TT && emp 
|--
  “ ((0 : Int) = (Always_pos (a) (b) (c))) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) (c : Int) ,
forall (PreH1 : ((Z.quot (b * b) 4) >= (a * c))) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (INT_MIN < a)) (PreH4 : (a <= INT_MAX)) (PreH5 : (INT_MIN < b)) (PreH6 : (b <= INT_MAX)) (PreH7 : (INT_MIN < c)) (PreH8 : (c <= INT_MAX)) ,
  TT && emp 
|--
  “ ((0 : Int) = (Always_pos (a) (b) (c))) ”
  &&  emp
)

noncomputable def Always_positive_simple_return_wit_3_split_goal_1 : Prop :=
  forall (a : Int) (b : Int) (c : Int) ,
forall (PreH1 : ((Z.quot (b * b) 4) >= (a * c))) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (INT_MIN < a)) (PreH4 : (a <= INT_MAX)) (PreH5 : (INT_MIN < b)) (PreH6 : (b <= INT_MAX)) (PreH7 : (INT_MIN < c)) (PreH8 : (c <= INT_MAX)) ,
  ((0 : Int) = (Always_pos (a) (b) (c)))

noncomputable def Always_positive_simple_return_wit_4 : Prop :=
  (
forall (a : Int) (b : Int) (c : Int) ,
forall (PreH1 : (a = (0 : Int))) (PreH2 : (INT_MIN < a)) (PreH3 : (a <= INT_MAX)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : (INT_MIN < c)) (PreH7 : (c <= INT_MAX)) ,
  TT && emp 
|--
  “ ((0 : Int) = (Always_pos (a) (b) (c))) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) (c : Int) ,
forall (PreH1 : (a = (0 : Int))) (PreH2 : (INT_MIN < a)) (PreH3 : (a <= INT_MAX)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : (INT_MIN < c)) (PreH7 : (c <= INT_MAX)) ,
  TT && emp 
|--
  “ ((0 : Int) = (Always_pos ((0 : Int)) (b) (c))) ”
  &&  emp
)

noncomputable def Always_positive_simple_return_wit_4_split_goal_1 : Prop :=
  forall (a : Int) (b : Int) (c : Int) ,
forall (PreH1 : (a = (0 : Int))) (PreH2 : (INT_MIN < a)) (PreH3 : (a <= INT_MAX)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : (INT_MIN < c)) (PreH7 : (c <= INT_MAX)) ,
  ((0 : Int) = (Always_pos ((0 : Int)) (b) (c)))

noncomputable def Always_positive_safety_wit_1 : Prop :=
  forall (a : Int) (b : Int) (c : Int) ,
forall (PreH1 : (INT_MIN < a)) (PreH2 : (a <= INT_MAX)) (PreH3 : (INT_MIN < b)) (PreH4 : (b <= INT_MAX)) (PreH5 : (INT_MIN < c)) (PreH6 : (c <= INT_MAX)) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def Always_positive_safety_wit_2 : Prop :=
  forall (a : Int) (b : Int) (c : Int) ,
forall (PreH1 : (a = (0 : Int))) (PreH2 : (INT_MIN < a)) (PreH3 : (a <= INT_MAX)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : (INT_MIN < c)) (PreH7 : (c <= INT_MAX)) ,
  ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def Always_positive_safety_wit_3 : Prop :=
  forall (a : Int) (b : Int) (c : Int) ,
forall (PreH1 : (a ≠ (0 : Int))) (PreH2 : (INT_MIN < a)) (PreH3 : (a <= INT_MAX)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : (INT_MIN < c)) (PreH7 : (c <= INT_MAX)) ,
  ((( &( "d" ) )) # Int |->_)
  ** ((( &( "delta2" ) )) # Int64 |->_)
  ** ((( &( "delta1" ) )) # Int64 |->_)
  ** ((( &( "delta0" ) )) # Int64 |->_)
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
|--
  “ ((b * b) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (b * b)) ”

noncomputable def Always_positive_safety_wit_4 : Prop :=
  forall (a : Int) (b : Int) (c : Int) ,
forall (PreH1 : (a ≠ (0 : Int))) (PreH2 : (INT_MIN < a)) (PreH3 : (a <= INT_MAX)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : (INT_MIN < c)) (PreH7 : (c <= INT_MAX)) ,
  ((( &( "d" ) )) # Int |->_)
  ** ((( &( "delta2" ) )) # Int64 |->_)
  ** ((( &( "delta1" ) )) # Int64 |-> ((b * b)))
  ** ((( &( "delta0" ) )) # Int64 |-> ((b * b)))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
|--
  “ ((a * c) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (a * c)) ”

noncomputable def Always_positive_safety_wit_5 : Prop :=
  forall (a : Int) (b : Int) (c : Int) ,
forall (PreH1 : (a ≠ (0 : Int))) (PreH2 : (INT_MIN < a)) (PreH3 : (a <= INT_MAX)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : (INT_MIN < c)) (PreH7 : (c <= INT_MAX)) ,
  ((( &( "d" ) )) # Int |->_)
  ** ((( &( "delta2" ) )) # Int64 |-> ((a * c)))
  ** ((( &( "delta1" ) )) # Int64 |-> ((b * b)))
  ** ((( &( "delta0" ) )) # Int64 |-> ((b * b)))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def Always_positive_safety_wit_6 : Prop :=
  forall (a : Int) (b : Int) (c : Int) ,
forall (PreH1 : ((a * c) <= (0 : Int))) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (INT_MIN < a)) (PreH4 : (a <= INT_MAX)) (PreH5 : (INT_MIN < b)) (PreH6 : (b <= INT_MAX)) (PreH7 : (INT_MIN < c)) (PreH8 : (c <= INT_MAX)) ,
  ((( &( "d" ) )) # Int |->_)
  ** ((( &( "delta2" ) )) # Int64 |-> ((a * c)))
  ** ((( &( "delta1" ) )) # Int64 |-> ((b * b)))
  ** ((( &( "delta0" ) )) # Int64 |-> ((b * b)))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def Always_positive_safety_wit_7 : Prop :=
  forall (a : Int) (b : Int) (c : Int) ,
forall (PreH1 : ((a * c) > (0 : Int))) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (INT_MIN < a)) (PreH4 : (a <= INT_MAX)) (PreH5 : (INT_MIN < b)) (PreH6 : (b <= INT_MAX)) (PreH7 : (INT_MIN < c)) (PreH8 : (c <= INT_MAX)) ,
  ((( &( "d" ) )) # Int |->_)
  ** ((( &( "delta2" ) )) # Int64 |-> ((a * c)))
  ** ((( &( "delta1" ) )) # Int64 |-> ((b * b)))
  ** ((( &( "delta0" ) )) # Int64 |-> ((b * b)))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
|--
  “ (4 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 4) ”

noncomputable def Always_positive_safety_wit_8 : Prop :=
  forall (a : Int) (b : Int) (c : Int) (d : Int) (delta0 : Int) (delta2 : Int) (delta1 : Int) ,
forall (PreH1 : (delta2 <= delta1)) (PreH2 : ((0 : Int) < d)) (PreH3 : (d <= 4)) (PreH4 : (delta0 = (b * b))) (PreH5 : (delta2 = (a * c))) (PreH6 : (delta0 = (delta1 + ((4 - d) * delta2)))) (PreH7 : ((a * c) > (0 : Int))) (PreH8 : (a ≠ (0 : Int))) (PreH9 : (INT_MIN < a)) (PreH10 : (a <= INT_MAX)) (PreH11 : (INT_MIN < b)) (PreH12 : (b <= INT_MAX)) (PreH13 : (INT_MIN < c)) (PreH14 : (c <= INT_MAX)) ,
  ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "delta0" ) )) # Int64 |-> (delta0))
  ** ((( &( "delta2" ) )) # Int64 |-> (delta2))
  ** ((( &( "delta1" ) )) # Int64 |-> (delta1))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
|--
  “ ((delta1 - delta2) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (delta1 - delta2)) ”

noncomputable def Always_positive_safety_wit_9 : Prop :=
  forall (a : Int) (b : Int) (c : Int) (d : Int) (delta0 : Int) (delta2 : Int) (delta1 : Int) ,
forall (PreH1 : (delta2 <= delta1)) (PreH2 : ((0 : Int) < d)) (PreH3 : (d <= 4)) (PreH4 : (delta0 = (b * b))) (PreH5 : (delta2 = (a * c))) (PreH6 : (delta0 = (delta1 + ((4 - d) * delta2)))) (PreH7 : ((a * c) > (0 : Int))) (PreH8 : (a ≠ (0 : Int))) (PreH9 : (INT_MIN < a)) (PreH10 : (a <= INT_MAX)) (PreH11 : (INT_MIN < b)) (PreH12 : (b <= INT_MAX)) (PreH13 : (INT_MIN < c)) (PreH14 : (c <= INT_MAX)) ,
  ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "delta0" ) )) # Int64 |-> (delta0))
  ** ((( &( "delta2" ) )) # Int64 |-> (delta2))
  ** ((( &( "delta1" ) )) # Int64 |-> ((delta1 - delta2)))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
|--
  “ ((d - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (d - 1)) ”

noncomputable def Always_positive_safety_wit_10 : Prop :=
  forall (a : Int) (b : Int) (c : Int) (d : Int) (delta0 : Int) (delta2 : Int) (delta1 : Int) ,
forall (PreH1 : (delta2 <= delta1)) (PreH2 : ((0 : Int) < d)) (PreH3 : (d <= 4)) (PreH4 : (delta0 = (b * b))) (PreH5 : (delta2 = (a * c))) (PreH6 : (delta0 = (delta1 + ((4 - d) * delta2)))) (PreH7 : ((a * c) > (0 : Int))) (PreH8 : (a ≠ (0 : Int))) (PreH9 : (INT_MIN < a)) (PreH10 : (a <= INT_MAX)) (PreH11 : (INT_MIN < b)) (PreH12 : (b <= INT_MAX)) (PreH13 : (INT_MIN < c)) (PreH14 : (c <= INT_MAX)) ,
  ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "delta0" ) )) # Int64 |-> (delta0))
  ** ((( &( "delta2" ) )) # Int64 |-> (delta2))
  ** ((( &( "delta1" ) )) # Int64 |-> ((delta1 - delta2)))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def Always_positive_safety_wit_11 : Prop :=
  forall (a : Int) (b : Int) (c : Int) (d : Int) (delta0 : Int) (delta2 : Int) (delta1 : Int) ,
forall (PreH1 : (delta2 <= delta1)) (PreH2 : ((0 : Int) < d)) (PreH3 : (d <= 4)) (PreH4 : (delta0 = (b * b))) (PreH5 : (delta2 = (a * c))) (PreH6 : (delta0 = (delta1 + ((4 - d) * delta2)))) (PreH7 : ((a * c) > (0 : Int))) (PreH8 : (a ≠ (0 : Int))) (PreH9 : (INT_MIN < a)) (PreH10 : (a <= INT_MAX)) (PreH11 : (INT_MIN < b)) (PreH12 : (b <= INT_MAX)) (PreH13 : (INT_MIN < c)) (PreH14 : (c <= INT_MAX)) ,
  ((( &( "d" ) )) # Int |-> ((d - 1)))
  ** ((( &( "delta0" ) )) # Int64 |-> (delta0))
  ** ((( &( "delta2" ) )) # Int64 |-> (delta2))
  ** ((( &( "delta1" ) )) # Int64 |-> ((delta1 - delta2)))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def Always_positive_safety_wit_12 : Prop :=
  forall (a : Int) (b : Int) (c : Int) (d : Int) (delta0 : Int) (delta2 : Int) (delta1 : Int) ,
forall (PreH1 : ((d - 1) = (0 : Int))) (PreH2 : (delta2 <= delta1)) (PreH3 : ((0 : Int) < d)) (PreH4 : (d <= 4)) (PreH5 : (delta0 = (b * b))) (PreH6 : (delta2 = (a * c))) (PreH7 : (delta0 = (delta1 + ((4 - d) * delta2)))) (PreH8 : ((a * c) > (0 : Int))) (PreH9 : (a ≠ (0 : Int))) (PreH10 : (INT_MIN < a)) (PreH11 : (a <= INT_MAX)) (PreH12 : (INT_MIN < b)) (PreH13 : (b <= INT_MAX)) (PreH14 : (INT_MIN < c)) (PreH15 : (c <= INT_MAX)) ,
  ((( &( "d" ) )) # Int |-> ((d - 1)))
  ** ((( &( "delta0" ) )) # Int64 |-> (delta0))
  ** ((( &( "delta2" ) )) # Int64 |-> (delta2))
  ** ((( &( "delta1" ) )) # Int64 |-> ((delta1 - delta2)))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def Always_positive_safety_wit_13 : Prop :=
  forall (a : Int) (b : Int) (c : Int) (d : Int) (delta0 : Int) (delta2 : Int) (delta1 : Int) ,
forall (PreH1 : ((delta1 - delta2) < (0 : Int))) (PreH2 : ((d - 1) = (0 : Int))) (PreH3 : (delta2 <= delta1)) (PreH4 : ((0 : Int) < d)) (PreH5 : (d <= 4)) (PreH6 : (delta0 = (b * b))) (PreH7 : (delta2 = (a * c))) (PreH8 : (delta0 = (delta1 + ((4 - d) * delta2)))) (PreH9 : ((a * c) > (0 : Int))) (PreH10 : (a ≠ (0 : Int))) (PreH11 : (INT_MIN < a)) (PreH12 : (a <= INT_MAX)) (PreH13 : (INT_MIN < b)) (PreH14 : (b <= INT_MAX)) (PreH15 : (INT_MIN < c)) (PreH16 : (c <= INT_MAX)) ,
  ((( &( "d" ) )) # Int |-> ((d - 1)))
  ** ((( &( "delta0" ) )) # Int64 |-> (delta0))
  ** ((( &( "delta2" ) )) # Int64 |-> (delta2))
  ** ((( &( "delta1" ) )) # Int64 |-> ((delta1 - delta2)))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
|--
  “ False ”

noncomputable def Always_positive_safety_wit_14 : Prop :=
  forall (a : Int) (b : Int) (c : Int) (d : Int) (delta0 : Int) (delta2 : Int) (delta1 : Int) ,
forall (PreH1 : ((delta1 - delta2) >= (0 : Int))) (PreH2 : ((d - 1) = (0 : Int))) (PreH3 : (delta2 <= delta1)) (PreH4 : ((0 : Int) < d)) (PreH5 : (d <= 4)) (PreH6 : (delta0 = (b * b))) (PreH7 : (delta2 = (a * c))) (PreH8 : (delta0 = (delta1 + ((4 - d) * delta2)))) (PreH9 : ((a * c) > (0 : Int))) (PreH10 : (a ≠ (0 : Int))) (PreH11 : (INT_MIN < a)) (PreH12 : (a <= INT_MAX)) (PreH13 : (INT_MIN < b)) (PreH14 : (b <= INT_MAX)) (PreH15 : (INT_MIN < c)) (PreH16 : (c <= INT_MAX)) ,
  ((( &( "d" ) )) # Int |-> ((d - 1)))
  ** ((( &( "delta0" ) )) # Int64 |-> (delta0))
  ** ((( &( "delta2" ) )) # Int64 |-> (delta2))
  ** ((( &( "delta1" ) )) # Int64 |-> ((delta1 - delta2)))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def Always_positive_safety_wit_15 : Prop :=
  forall (a : Int) (b : Int) (c : Int) ,
forall (PreH1 : ((a * c) <= (0 : Int))) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (INT_MIN < a)) (PreH4 : (a <= INT_MAX)) (PreH5 : (INT_MIN < b)) (PreH6 : (b <= INT_MAX)) (PreH7 : (INT_MIN < c)) (PreH8 : (c <= INT_MAX)) ,
  ((( &( "d" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "delta2" ) )) # Int64 |-> ((a * c)))
  ** ((( &( "delta1" ) )) # Int64 |-> ((b * b)))
  ** ((( &( "delta0" ) )) # Int64 |-> ((b * b)))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def Always_positive_safety_wit_16 : Prop :=
  forall (a : Int) (b : Int) (c : Int) (d : Int) (delta0 : Int) (delta2 : Int) (delta1 : Int) ,
forall (PreH1 : (delta2 > delta1)) (PreH2 : ((0 : Int) < d)) (PreH3 : (d <= 4)) (PreH4 : (delta0 = (b * b))) (PreH5 : (delta2 = (a * c))) (PreH6 : (delta0 = (delta1 + ((4 - d) * delta2)))) (PreH7 : ((a * c) > (0 : Int))) (PreH8 : (a ≠ (0 : Int))) (PreH9 : (INT_MIN < a)) (PreH10 : (a <= INT_MAX)) (PreH11 : (INT_MIN < b)) (PreH12 : (b <= INT_MAX)) (PreH13 : (INT_MIN < c)) (PreH14 : (c <= INT_MAX)) ,
  ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "delta0" ) )) # Int64 |-> (delta0))
  ** ((( &( "delta2" ) )) # Int64 |-> (delta2))
  ** ((( &( "delta1" ) )) # Int64 |-> (delta1))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def Always_positive_safety_wit_17 : Prop :=
  forall (a : Int) (b : Int) (c : Int) (d : Int) (delta0 : Int) (delta2 : Int) (delta1 : Int) ,
forall (PreH1 : ((delta1 - delta2) >= (0 : Int))) (PreH2 : ((d - 1) = (0 : Int))) (PreH3 : (delta2 <= delta1)) (PreH4 : ((0 : Int) < d)) (PreH5 : (d <= 4)) (PreH6 : (delta0 = (b * b))) (PreH7 : (delta2 = (a * c))) (PreH8 : (delta0 = (delta1 + ((4 - d) * delta2)))) (PreH9 : ((a * c) > (0 : Int))) (PreH10 : (a ≠ (0 : Int))) (PreH11 : (INT_MIN < a)) (PreH12 : (a <= INT_MAX)) (PreH13 : (INT_MIN < b)) (PreH14 : (b <= INT_MAX)) (PreH15 : (INT_MIN < c)) (PreH16 : (c <= INT_MAX)) ,
  ((( &( "d" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "delta0" ) )) # Int64 |-> (delta0))
  ** ((( &( "delta2" ) )) # Int64 |-> (delta2))
  ** ((( &( "delta1" ) )) # Int64 |-> ((delta1 - delta2)))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def Always_positive_safety_wit_18 : Prop :=
  forall (a : Int) (b : Int) (c : Int) (d : Int) (delta0 : Int) (delta2 : Int) (delta1 : Int) ,
forall (PreH1 : (d = (0 : Int))) (PreH2 : (delta2 > delta1)) (PreH3 : ((0 : Int) < d)) (PreH4 : (d <= 4)) (PreH5 : (delta0 = (b * b))) (PreH6 : (delta2 = (a * c))) (PreH7 : (delta0 = (delta1 + ((4 - d) * delta2)))) (PreH8 : ((a * c) > (0 : Int))) (PreH9 : (a ≠ (0 : Int))) (PreH10 : (INT_MIN < a)) (PreH11 : (a <= INT_MAX)) (PreH12 : (INT_MIN < b)) (PreH13 : (b <= INT_MAX)) (PreH14 : (INT_MIN < c)) (PreH15 : (c <= INT_MAX)) ,
  ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "delta0" ) )) # Int64 |-> (delta0))
  ** ((( &( "delta2" ) )) # Int64 |-> (delta2))
  ** ((( &( "delta1" ) )) # Int64 |-> (delta1))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
|--
  “ False ”

noncomputable def Always_positive_safety_wit_19 : Prop :=
  forall (a : Int) (b : Int) (c : Int) ,
forall (PreH1 : ((a * c) <= (0 : Int))) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (INT_MIN < a)) (PreH4 : (a <= INT_MAX)) (PreH5 : (INT_MIN < b)) (PreH6 : (b <= INT_MAX)) (PreH7 : (INT_MIN < c)) (PreH8 : (c <= INT_MAX)) ,
  ((( &( "d" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "delta2" ) )) # Int64 |-> ((a * c)))
  ** ((( &( "delta1" ) )) # Int64 |-> ((b * b)))
  ** ((( &( "delta0" ) )) # Int64 |-> ((b * b)))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def Always_positive_safety_wit_20 : Prop :=
  forall (a : Int) (b : Int) (c : Int) (d : Int) (delta0 : Int) (delta2 : Int) (delta1 : Int) ,
forall (PreH1 : ((delta1 - delta2) >= (0 : Int))) (PreH2 : ((d - 1) = (0 : Int))) (PreH3 : (delta2 <= delta1)) (PreH4 : ((0 : Int) < d)) (PreH5 : (d <= 4)) (PreH6 : (delta0 = (b * b))) (PreH7 : (delta2 = (a * c))) (PreH8 : (delta0 = (delta1 + ((4 - d) * delta2)))) (PreH9 : ((a * c) > (0 : Int))) (PreH10 : (a ≠ (0 : Int))) (PreH11 : (INT_MIN < a)) (PreH12 : (a <= INT_MAX)) (PreH13 : (INT_MIN < b)) (PreH14 : (b <= INT_MAX)) (PreH15 : (INT_MIN < c)) (PreH16 : (c <= INT_MAX)) ,
  ((( &( "d" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "delta0" ) )) # Int64 |-> (delta0))
  ** ((( &( "delta2" ) )) # Int64 |-> (delta2))
  ** ((( &( "delta1" ) )) # Int64 |-> ((delta1 - delta2)))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def Always_positive_safety_wit_21 : Prop :=
  forall (a : Int) (b : Int) (c : Int) (d : Int) (delta0 : Int) (delta2 : Int) (delta1 : Int) ,
forall (PreH1 : (d ≠ (0 : Int))) (PreH2 : (delta2 > delta1)) (PreH3 : ((0 : Int) < d)) (PreH4 : (d <= 4)) (PreH5 : (delta0 = (b * b))) (PreH6 : (delta2 = (a * c))) (PreH7 : (delta0 = (delta1 + ((4 - d) * delta2)))) (PreH8 : ((a * c) > (0 : Int))) (PreH9 : (a ≠ (0 : Int))) (PreH10 : (INT_MIN < a)) (PreH11 : (a <= INT_MAX)) (PreH12 : (INT_MIN < b)) (PreH13 : (b <= INT_MAX)) (PreH14 : (INT_MIN < c)) (PreH15 : (c <= INT_MAX)) ,
  ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "delta0" ) )) # Int64 |-> (delta0))
  ** ((( &( "delta2" ) )) # Int64 |-> (delta2))
  ** ((( &( "delta1" ) )) # Int64 |-> (delta1))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def Always_positive_safety_wit_22 : Prop :=
  forall (a : Int) (b : Int) (c : Int) (d : Int) (delta0 : Int) (delta2 : Int) (delta1 : Int) ,
forall (PreH1 : (a > (0 : Int))) (PreH2 : (d ≠ (0 : Int))) (PreH3 : (delta2 > delta1)) (PreH4 : ((0 : Int) < d)) (PreH5 : (d <= 4)) (PreH6 : (delta0 = (b * b))) (PreH7 : (delta2 = (a * c))) (PreH8 : (delta0 = (delta1 + ((4 - d) * delta2)))) (PreH9 : ((a * c) > (0 : Int))) (PreH10 : (a ≠ (0 : Int))) (PreH11 : (INT_MIN < a)) (PreH12 : (a <= INT_MAX)) (PreH13 : (INT_MIN < b)) (PreH14 : (b <= INT_MAX)) (PreH15 : (INT_MIN < c)) (PreH16 : (c <= INT_MAX)) ,
  ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "delta0" ) )) # Int64 |-> (delta0))
  ** ((( &( "delta2" ) )) # Int64 |-> (delta2))
  ** ((( &( "delta1" ) )) # Int64 |-> (delta1))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def Always_positive_safety_wit_23 : Prop :=
  forall (a : Int) (b : Int) (c : Int) (d : Int) (delta0 : Int) (delta2 : Int) (delta1 : Int) ,
forall (PreH1 : (a <= (0 : Int))) (PreH2 : (d ≠ (0 : Int))) (PreH3 : (delta2 > delta1)) (PreH4 : ((0 : Int) < d)) (PreH5 : (d <= 4)) (PreH6 : (delta0 = (b * b))) (PreH7 : (delta2 = (a * c))) (PreH8 : (delta0 = (delta1 + ((4 - d) * delta2)))) (PreH9 : ((a * c) > (0 : Int))) (PreH10 : (a ≠ (0 : Int))) (PreH11 : (INT_MIN < a)) (PreH12 : (a <= INT_MAX)) (PreH13 : (INT_MIN < b)) (PreH14 : (b <= INT_MAX)) (PreH15 : (INT_MIN < c)) (PreH16 : (c <= INT_MAX)) ,
  ((( &( "d" ) )) # Int |-> (d))
  ** ((( &( "delta0" ) )) # Int64 |-> (delta0))
  ** ((( &( "delta2" ) )) # Int64 |-> (delta2))
  ** ((( &( "delta1" ) )) # Int64 |-> (delta1))
  ** ((( &( "a" ) )) # Int |-> (a))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "c" ) )) # Int |-> (c))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def Always_positive_entail_wit_1 : Prop :=
  forall (a : Int) (b : Int) (c : Int) ,
forall (PreH1 : ((a * c) > (0 : Int))) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (INT_MIN < a)) (PreH4 : (a <= INT_MAX)) (PreH5 : (INT_MIN < b)) (PreH6 : (b <= INT_MAX)) (PreH7 : (INT_MIN < c)) (PreH8 : (c <= INT_MAX)) ,
  TT && emp 
|--
  “ ((0 : Int) < 4) ” &&
  “ (4 <= 4) ” &&
  “ ((b * b) = (b * b)) ” &&
  “ ((a * c) = (a * c)) ” &&
  “ ((b * b) = ((b * b) + ((4 - 4) * (a * c)))) ” &&
  “ ((a * c) > (0 : Int)) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (INT_MIN < a) ” &&
  “ (a <= INT_MAX) ” &&
  “ (INT_MIN < b) ” &&
  “ (b <= INT_MAX) ” &&
  “ (INT_MIN < c) ” &&
  “ (c <= INT_MAX) ”
  &&  emp

noncomputable def Always_positive_entail_wit_2 : Prop :=
  (
forall (a : Int) (b : Int) (c : Int) (d : Int) (delta0 : Int) (delta2 : Int) (delta1 : Int) ,
forall (PreH1 : ((d - 1) ≠ (0 : Int))) (PreH2 : (delta2 <= delta1)) (PreH3 : ((0 : Int) < d)) (PreH4 : (d <= 4)) (PreH5 : (delta0 = (b * b))) (PreH6 : (delta2 = (a * c))) (PreH7 : (delta0 = (delta1 + ((4 - d) * delta2)))) (PreH8 : ((a * c) > (0 : Int))) (PreH9 : (a ≠ (0 : Int))) (PreH10 : (INT_MIN < a)) (PreH11 : (a <= INT_MAX)) (PreH12 : (INT_MIN < b)) (PreH13 : (b <= INT_MAX)) (PreH14 : (INT_MIN < c)) (PreH15 : (c <= INT_MAX)) ,
  TT && emp 
|--
  “ ((0 : Int) < (d - 1)) ” &&
  “ ((d - 1) <= 4) ” &&
  “ (delta0 = (b * b)) ” &&
  “ (delta2 = (a * c)) ” &&
  “ (delta0 = ((delta1 - delta2) + ((4 - (d - 1)) * delta2))) ” &&
  “ ((a * c) > (0 : Int)) ” &&
  “ (a ≠ (0 : Int)) ” &&
  “ (INT_MIN < a) ” &&
  “ (a <= INT_MAX) ” &&
  “ (INT_MIN < b) ” &&
  “ (b <= INT_MAX) ” &&
  “ (INT_MIN < c) ” &&
  “ (c <= INT_MAX) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) (c : Int) (d : Int) (delta0 : Int) (delta2 : Int) (delta1 : Int) ,
forall (PreH1 : ((d - 1) ≠ (0 : Int))) (PreH2 : (delta2 <= delta1)) (PreH3 : ((0 : Int) < d)) (PreH4 : (d <= 4)) (PreH5 : (delta0 = (b * b))) (PreH6 : (delta2 = (a * c))) (PreH7 : (delta0 = (delta1 + ((4 - d) * delta2)))) (PreH8 : ((a * c) > (0 : Int))) (PreH9 : (a ≠ (0 : Int))) (PreH10 : (INT_MIN < a)) (PreH11 : (a <= INT_MAX)) (PreH12 : (INT_MIN < b)) (PreH13 : (b <= INT_MAX)) (PreH14 : (INT_MIN < c)) (PreH15 : (c <= INT_MAX)) ,
  TT && emp 
|--
  “ ((b * b) = ((delta1 - (a * c)) + ((4 - (d - 1)) * (a * c)))) ”
  &&  emp
)

noncomputable def Always_positive_entail_wit_2_split_goal_1 : Prop :=
  forall (a : Int) (b : Int) (c : Int) (d : Int) (delta0 : Int) (delta2 : Int) (delta1 : Int) ,
forall (PreH1 : ((d - 1) ≠ (0 : Int))) (PreH2 : (delta2 <= delta1)) (PreH3 : ((0 : Int) < d)) (PreH4 : (d <= 4)) (PreH5 : (delta0 = (b * b))) (PreH6 : (delta2 = (a * c))) (PreH7 : (delta0 = (delta1 + ((4 - d) * delta2)))) (PreH8 : ((a * c) > (0 : Int))) (PreH9 : (a ≠ (0 : Int))) (PreH10 : (INT_MIN < a)) (PreH11 : (a <= INT_MAX)) (PreH12 : (INT_MIN < b)) (PreH13 : (b <= INT_MAX)) (PreH14 : (INT_MIN < c)) (PreH15 : (c <= INT_MAX)) ,
  ((b * b) = ((delta1 - (a * c)) + ((4 - (d - 1)) * (a * c))))

noncomputable def Always_positive_return_wit_1 : Prop :=
  (
forall (a : Int) (b : Int) (c : Int) (d : Int) (delta0 : Int) (delta2 : Int) (delta1 : Int) ,
forall (PreH1 : (a <= (0 : Int))) (PreH2 : (d ≠ (0 : Int))) (PreH3 : (delta2 > delta1)) (PreH4 : ((0 : Int) < d)) (PreH5 : (d <= 4)) (PreH6 : (delta0 = (b * b))) (PreH7 : (delta2 = (a * c))) (PreH8 : (delta0 = (delta1 + ((4 - d) * delta2)))) (PreH9 : ((a * c) > (0 : Int))) (PreH10 : (a ≠ (0 : Int))) (PreH11 : (INT_MIN < a)) (PreH12 : (a <= INT_MAX)) (PreH13 : (INT_MIN < b)) (PreH14 : (b <= INT_MAX)) (PreH15 : (INT_MIN < c)) (PreH16 : (c <= INT_MAX)) ,
  TT && emp 
|--
  “ ((0 : Int) = (Always_pos (a) (b) (c))) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) (c : Int) (d : Int) (delta0 : Int) (delta2 : Int) (delta1 : Int) ,
forall (PreH1 : (a <= (0 : Int))) (PreH2 : (d ≠ (0 : Int))) (PreH3 : (delta2 > delta1)) (PreH4 : ((0 : Int) < d)) (PreH5 : (d <= 4)) (PreH6 : (delta0 = (b * b))) (PreH7 : (delta2 = (a * c))) (PreH8 : (delta0 = (delta1 + ((4 - d) * delta2)))) (PreH9 : ((a * c) > (0 : Int))) (PreH10 : (a ≠ (0 : Int))) (PreH11 : (INT_MIN < a)) (PreH12 : (a <= INT_MAX)) (PreH13 : (INT_MIN < b)) (PreH14 : (b <= INT_MAX)) (PreH15 : (INT_MIN < c)) (PreH16 : (c <= INT_MAX)) ,
  TT && emp 
|--
  “ ((0 : Int) = (Always_pos (a) (b) (c))) ”
  &&  emp
)

noncomputable def Always_positive_return_wit_1_split_goal_1 : Prop :=
  forall (a : Int) (b : Int) (c : Int) (d : Int) (delta0 : Int) (delta2 : Int) (delta1 : Int) ,
forall (PreH1 : (a <= (0 : Int))) (PreH2 : (d ≠ (0 : Int))) (PreH3 : (delta2 > delta1)) (PreH4 : ((0 : Int) < d)) (PreH5 : (d <= 4)) (PreH6 : (delta0 = (b * b))) (PreH7 : (delta2 = (a * c))) (PreH8 : (delta0 = (delta1 + ((4 - d) * delta2)))) (PreH9 : ((a * c) > (0 : Int))) (PreH10 : (a ≠ (0 : Int))) (PreH11 : (INT_MIN < a)) (PreH12 : (a <= INT_MAX)) (PreH13 : (INT_MIN < b)) (PreH14 : (b <= INT_MAX)) (PreH15 : (INT_MIN < c)) (PreH16 : (c <= INT_MAX)) ,
  ((0 : Int) = (Always_pos (a) (b) (c)))

noncomputable def Always_positive_return_wit_2 : Prop :=
  (
forall (a : Int) (b : Int) (c : Int) (d : Int) (delta0 : Int) (delta2 : Int) (delta1 : Int) ,
forall (PreH1 : (a > (0 : Int))) (PreH2 : (d ≠ (0 : Int))) (PreH3 : (delta2 > delta1)) (PreH4 : ((0 : Int) < d)) (PreH5 : (d <= 4)) (PreH6 : (delta0 = (b * b))) (PreH7 : (delta2 = (a * c))) (PreH8 : (delta0 = (delta1 + ((4 - d) * delta2)))) (PreH9 : ((a * c) > (0 : Int))) (PreH10 : (a ≠ (0 : Int))) (PreH11 : (INT_MIN < a)) (PreH12 : (a <= INT_MAX)) (PreH13 : (INT_MIN < b)) (PreH14 : (b <= INT_MAX)) (PreH15 : (INT_MIN < c)) (PreH16 : (c <= INT_MAX)) ,
  TT && emp 
|--
  “ (1 = (Always_pos (a) (b) (c))) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) (c : Int) (d : Int) (delta0 : Int) (delta2 : Int) (delta1 : Int) ,
forall (PreH1 : (a > (0 : Int))) (PreH2 : (d ≠ (0 : Int))) (PreH3 : (delta2 > delta1)) (PreH4 : ((0 : Int) < d)) (PreH5 : (d <= 4)) (PreH6 : (delta0 = (b * b))) (PreH7 : (delta2 = (a * c))) (PreH8 : (delta0 = (delta1 + ((4 - d) * delta2)))) (PreH9 : ((a * c) > (0 : Int))) (PreH10 : (a ≠ (0 : Int))) (PreH11 : (INT_MIN < a)) (PreH12 : (a <= INT_MAX)) (PreH13 : (INT_MIN < b)) (PreH14 : (b <= INT_MAX)) (PreH15 : (INT_MIN < c)) (PreH16 : (c <= INT_MAX)) ,
  TT && emp 
|--
  “ (1 = (Always_pos (a) (b) (c))) ”
  &&  emp
)

noncomputable def Always_positive_return_wit_2_split_goal_1 : Prop :=
  forall (a : Int) (b : Int) (c : Int) (d : Int) (delta0 : Int) (delta2 : Int) (delta1 : Int) ,
forall (PreH1 : (a > (0 : Int))) (PreH2 : (d ≠ (0 : Int))) (PreH3 : (delta2 > delta1)) (PreH4 : ((0 : Int) < d)) (PreH5 : (d <= 4)) (PreH6 : (delta0 = (b * b))) (PreH7 : (delta2 = (a * c))) (PreH8 : (delta0 = (delta1 + ((4 - d) * delta2)))) (PreH9 : ((a * c) > (0 : Int))) (PreH10 : (a ≠ (0 : Int))) (PreH11 : (INT_MIN < a)) (PreH12 : (a <= INT_MAX)) (PreH13 : (INT_MIN < b)) (PreH14 : (b <= INT_MAX)) (PreH15 : (INT_MIN < c)) (PreH16 : (c <= INT_MAX)) ,
  (1 = (Always_pos (a) (b) (c)))

noncomputable def Always_positive_return_wit_3 : Prop :=
  (
forall (a : Int) (b : Int) (c : Int) ,
forall (PreH1 : ((a * c) <= (0 : Int))) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (INT_MIN < a)) (PreH4 : (a <= INT_MAX)) (PreH5 : (INT_MIN < b)) (PreH6 : (b <= INT_MAX)) (PreH7 : (INT_MIN < c)) (PreH8 : (c <= INT_MAX)) ,
  TT && emp 
|--
  “ ((0 : Int) = (Always_pos (a) (b) (c))) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) (c : Int) ,
forall (PreH1 : ((a * c) <= (0 : Int))) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (INT_MIN < a)) (PreH4 : (a <= INT_MAX)) (PreH5 : (INT_MIN < b)) (PreH6 : (b <= INT_MAX)) (PreH7 : (INT_MIN < c)) (PreH8 : (c <= INT_MAX)) ,
  TT && emp 
|--
  “ ((0 : Int) = (Always_pos (a) (b) (c))) ”
  &&  emp
)

noncomputable def Always_positive_return_wit_3_split_goal_1 : Prop :=
  forall (a : Int) (b : Int) (c : Int) ,
forall (PreH1 : ((a * c) <= (0 : Int))) (PreH2 : (a ≠ (0 : Int))) (PreH3 : (INT_MIN < a)) (PreH4 : (a <= INT_MAX)) (PreH5 : (INT_MIN < b)) (PreH6 : (b <= INT_MAX)) (PreH7 : (INT_MIN < c)) (PreH8 : (c <= INT_MAX)) ,
  ((0 : Int) = (Always_pos (a) (b) (c)))

noncomputable def Always_positive_return_wit_4 : Prop :=
  (
forall (a : Int) (b : Int) (c : Int) (d : Int) (delta0 : Int) (delta2 : Int) (delta1 : Int) ,
forall (PreH1 : ((delta1 - delta2) >= (0 : Int))) (PreH2 : ((d - 1) = (0 : Int))) (PreH3 : (delta2 <= delta1)) (PreH4 : ((0 : Int) < d)) (PreH5 : (d <= 4)) (PreH6 : (delta0 = (b * b))) (PreH7 : (delta2 = (a * c))) (PreH8 : (delta0 = (delta1 + ((4 - d) * delta2)))) (PreH9 : ((a * c) > (0 : Int))) (PreH10 : (a ≠ (0 : Int))) (PreH11 : (INT_MIN < a)) (PreH12 : (a <= INT_MAX)) (PreH13 : (INT_MIN < b)) (PreH14 : (b <= INT_MAX)) (PreH15 : (INT_MIN < c)) (PreH16 : (c <= INT_MAX)) ,
  TT && emp 
|--
  “ ((0 : Int) = (Always_pos (a) (b) (c))) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) (c : Int) (d : Int) (delta0 : Int) (delta2 : Int) (delta1 : Int) ,
forall (PreH1 : ((delta1 - delta2) >= (0 : Int))) (PreH2 : ((d - 1) = (0 : Int))) (PreH3 : (delta2 <= delta1)) (PreH4 : ((0 : Int) < d)) (PreH5 : (d <= 4)) (PreH6 : (delta0 = (b * b))) (PreH7 : (delta2 = (a * c))) (PreH8 : (delta0 = (delta1 + ((4 - d) * delta2)))) (PreH9 : ((a * c) > (0 : Int))) (PreH10 : (a ≠ (0 : Int))) (PreH11 : (INT_MIN < a)) (PreH12 : (a <= INT_MAX)) (PreH13 : (INT_MIN < b)) (PreH14 : (b <= INT_MAX)) (PreH15 : (INT_MIN < c)) (PreH16 : (c <= INT_MAX)) ,
  TT && emp 
|--
  “ ((0 : Int) = (Always_pos (a) (b) (c))) ”
  &&  emp
)

noncomputable def Always_positive_return_wit_4_split_goal_1 : Prop :=
  forall (a : Int) (b : Int) (c : Int) (d : Int) (delta0 : Int) (delta2 : Int) (delta1 : Int) ,
forall (PreH1 : ((delta1 - delta2) >= (0 : Int))) (PreH2 : ((d - 1) = (0 : Int))) (PreH3 : (delta2 <= delta1)) (PreH4 : ((0 : Int) < d)) (PreH5 : (d <= 4)) (PreH6 : (delta0 = (b * b))) (PreH7 : (delta2 = (a * c))) (PreH8 : (delta0 = (delta1 + ((4 - d) * delta2)))) (PreH9 : ((a * c) > (0 : Int))) (PreH10 : (a ≠ (0 : Int))) (PreH11 : (INT_MIN < a)) (PreH12 : (a <= INT_MAX)) (PreH13 : (INT_MIN < b)) (PreH14 : (b <= INT_MAX)) (PreH15 : (INT_MIN < c)) (PreH16 : (c <= INT_MAX)) ,
  ((0 : Int) = (Always_pos (a) (b) (c)))

noncomputable def Always_positive_return_wit_5 : Prop :=
  (
forall (a : Int) (b : Int) (c : Int) ,
forall (PreH1 : (a = (0 : Int))) (PreH2 : (INT_MIN < a)) (PreH3 : (a <= INT_MAX)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : (INT_MIN < c)) (PreH7 : (c <= INT_MAX)) ,
  TT && emp 
|--
  “ ((0 : Int) = (Always_pos (a) (b) (c))) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) (c : Int) ,
forall (PreH1 : (a = (0 : Int))) (PreH2 : (INT_MIN < a)) (PreH3 : (a <= INT_MAX)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : (INT_MIN < c)) (PreH7 : (c <= INT_MAX)) ,
  TT && emp 
|--
  “ ((0 : Int) = (Always_pos ((0 : Int)) (b) (c))) ”
  &&  emp
)

noncomputable def Always_positive_return_wit_5_split_goal_1 : Prop :=
  forall (a : Int) (b : Int) (c : Int) ,
forall (PreH1 : (a = (0 : Int))) (PreH2 : (INT_MIN < a)) (PreH3 : (a <= INT_MAX)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : (INT_MIN < c)) (PreH7 : (c <= INT_MAX)) ,
  ((0 : Int) = (Always_pos ((0 : Int)) (b) (c)))


structure VC_Correct : Type where
  proof_of_Always_positive_simple_safety_wit_1 : Always_positive_simple_safety_wit_1
  proof_of_Always_positive_simple_safety_wit_2 : Always_positive_simple_safety_wit_2
  proof_of_Always_positive_simple_safety_wit_3 : Always_positive_simple_safety_wit_3
  proof_of_Always_positive_simple_safety_wit_4 : Always_positive_simple_safety_wit_4
  proof_of_Always_positive_simple_safety_wit_5 : Always_positive_simple_safety_wit_5
  proof_of_Always_positive_simple_safety_wit_6 : Always_positive_simple_safety_wit_6
  proof_of_Always_positive_simple_safety_wit_7 : Always_positive_simple_safety_wit_7
  proof_of_Always_positive_simple_safety_wit_8 : Always_positive_simple_safety_wit_8
  proof_of_Always_positive_simple_safety_wit_9 : Always_positive_simple_safety_wit_9
  proof_of_Always_positive_simple_safety_wit_10 : Always_positive_simple_safety_wit_10
  proof_of_Always_positive_safety_wit_1 : Always_positive_safety_wit_1
  proof_of_Always_positive_safety_wit_2 : Always_positive_safety_wit_2
  proof_of_Always_positive_safety_wit_3 : Always_positive_safety_wit_3
  proof_of_Always_positive_safety_wit_4 : Always_positive_safety_wit_4
  proof_of_Always_positive_safety_wit_5 : Always_positive_safety_wit_5
  proof_of_Always_positive_safety_wit_6 : Always_positive_safety_wit_6
  proof_of_Always_positive_safety_wit_7 : Always_positive_safety_wit_7
  proof_of_Always_positive_safety_wit_8 : Always_positive_safety_wit_8
  proof_of_Always_positive_safety_wit_9 : Always_positive_safety_wit_9
  proof_of_Always_positive_safety_wit_10 : Always_positive_safety_wit_10
  proof_of_Always_positive_safety_wit_11 : Always_positive_safety_wit_11
  proof_of_Always_positive_safety_wit_12 : Always_positive_safety_wit_12
  proof_of_Always_positive_safety_wit_13 : Always_positive_safety_wit_13
  proof_of_Always_positive_safety_wit_14 : Always_positive_safety_wit_14
  proof_of_Always_positive_safety_wit_15 : Always_positive_safety_wit_15
  proof_of_Always_positive_safety_wit_16 : Always_positive_safety_wit_16
  proof_of_Always_positive_safety_wit_17 : Always_positive_safety_wit_17
  proof_of_Always_positive_safety_wit_18 : Always_positive_safety_wit_18
  proof_of_Always_positive_safety_wit_19 : Always_positive_safety_wit_19
  proof_of_Always_positive_safety_wit_20 : Always_positive_safety_wit_20
  proof_of_Always_positive_safety_wit_21 : Always_positive_safety_wit_21
  proof_of_Always_positive_safety_wit_22 : Always_positive_safety_wit_22
  proof_of_Always_positive_safety_wit_23 : Always_positive_safety_wit_23
  proof_of_Always_positive_entail_wit_1 : Always_positive_entail_wit_1
  proof_of_Always_positive_simple_return_wit_1 : Always_positive_simple_return_wit_1
  proof_of_Always_positive_simple_return_wit_2 : Always_positive_simple_return_wit_2
  proof_of_Always_positive_simple_return_wit_3 : Always_positive_simple_return_wit_3
  proof_of_Always_positive_simple_return_wit_4 : Always_positive_simple_return_wit_4
  proof_of_Always_positive_entail_wit_2 : Always_positive_entail_wit_2
  proof_of_Always_positive_return_wit_1 : Always_positive_return_wit_1
  proof_of_Always_positive_return_wit_2 : Always_positive_return_wit_2
  proof_of_Always_positive_return_wit_3 : Always_positive_return_wit_3
  proof_of_Always_positive_return_wit_4 : Always_positive_return_wit_4
  proof_of_Always_positive_return_wit_5 : Always_positive_return_wit_5

end SimpleC.EE.QCP_demos_human.simple_arith.Always_pos_goal
