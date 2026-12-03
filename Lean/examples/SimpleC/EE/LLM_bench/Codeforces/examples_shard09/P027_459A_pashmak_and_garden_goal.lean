import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P027_459A_pashmak_and_garden_lib


set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P027_459A_pashmak_and_garden_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes
open SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P027_459A_pashmak_and_garden_lib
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

noncomputable def iabs_safety_wit_1 : Prop :=
  forall (x : Int) ,
forall (PreH1 : (x < (0 : Int))) (PreH2 : ((-200) <= x)) (PreH3 : (x <= 200)) ,
  ((( &( "x" ) )) # Int |-> (x))
|--
  “ (x ≠ (INT_MIN)) ”

noncomputable def iabs_safety_wit_2 : Prop :=
  forall (x : Int) ,
forall (PreH1 : ((-200) <= x)) (PreH2 : (x <= 200)) ,
  ((( &( "x" ) )) # Int |-> (x))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def iabs_return_wit_1 : Prop :=
  (
forall (x : Int) ,
forall (PreH1 : (x < (0 : Int))) (PreH2 : ((-200) <= x)) (PreH3 : (x <= 200)) ,
  TT && emp 
|--
  “ ((-x) = (Z.abs (x))) ”
  &&  emp
) ∨
(
forall (x : Int) ,
forall (PreH1 : (x < (0 : Int))) (PreH2 : ((-200) <= x)) (PreH3 : (x <= 200)) ,
  TT && emp 
|--
  “ ((-x) = (Z.abs (x))) ”
  &&  emp
)

noncomputable def iabs_return_wit_1_split_goal_1 : Prop :=
  forall (x : Int) ,
forall (PreH1 : (x < (0 : Int))) (PreH2 : ((-200) <= x)) (PreH3 : (x <= 200)) ,
  ((-x) = (Z.abs (x)))

noncomputable def iabs_return_wit_2 : Prop :=
  (
forall (x : Int) ,
forall (PreH1 : (x >= (0 : Int))) (PreH2 : ((-200) <= x)) (PreH3 : (x <= 200)) ,
  TT && emp 
|--
  “ (x = (Z.abs (x))) ”
  &&  emp
) ∨
(
forall (x : Int) ,
forall (PreH1 : (x >= (0 : Int))) (PreH2 : ((-200) <= x)) (PreH3 : (x <= 200)) ,
  TT && emp 
|--
  “ (x = (Z.abs (x))) ”
  &&  emp
)

noncomputable def iabs_return_wit_2_split_goal_1 : Prop :=
  forall (x : Int) ,
forall (PreH1 : (x >= (0 : Int))) (PreH2 : ((-200) <= x)) (PreH3 : (x <= 200)) ,
  (x = (Z.abs (x)))

noncomputable def solver_safety_wit_1 : Prop :=
  forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (out : Int) ,
forall (PreH1 : (x1 = x2)) (PreH2 : ((-100) <= x1)) (PreH3 : (x1 <= 100)) (PreH4 : ((-100) <= y1)) (PreH5 : (y1 <= 100)) (PreH6 : ((-100) <= x2)) (PreH7 : (x2 <= 100)) (PreH8 : ((-100) <= y2)) (PreH9 : (y2 <= 100)) (PreH10 : (Pre x1 y1 x2 y2)) ,
  ((( &( "d" ) )) # Int |->_)
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.undef_full out 4)
|--
  “ ((y1 - y2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (y1 - y2)) ”

noncomputable def solver_safety_wit_2 : Prop :=
  forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (out : Int) (retval : Int) ,
forall (PreH1 : (retval = (Z.abs ((y1 - y2))))) (PreH2 : (x1 = x2)) (PreH3 : ((-100) <= x1)) (PreH4 : (x1 <= 100)) (PreH5 : ((-100) <= y1)) (PreH6 : (y1 <= 100)) (PreH7 : ((-100) <= x2)) (PreH8 : (x2 <= 100)) (PreH9 : ((-100) <= y2)) (PreH10 : (y2 <= 100)) (PreH11 : (Pre x1 y1 x2 y2)) ,
  ((( &( "d" ) )) # Int |-> (retval))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.undef_full out 4)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_3 : Prop :=
  (
forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (out : Int) (retval : Int) ,
forall (PreH1 : (retval = (Z.abs ((y1 - y2))))) (PreH2 : (x1 = x2)) (PreH3 : ((-100) <= x1)) (PreH4 : (x1 <= 100)) (PreH5 : ((-100) <= y1)) (PreH6 : (y1 <= 100)) (PreH7 : ((-100) <= x2)) (PreH8 : (x2 <= 100)) (PreH9 : ((-100) <= y2)) (PreH10 : (y2 <= 100)) (PreH11 : (Pre x1 y1 x2 y2)) ,
  ((( &( "d" ) )) # Int |-> (retval))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.undef_full out 4)
|--
  “ ((x1 + retval) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (x1 + retval)) ”
) ∨
(
forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (out : Int) (retval : Int) ,
forall (PreH1 : (retval = (Z.abs ((y1 - y2))))) (PreH2 : (x1 = x2)) (PreH3 : ((-100) <= x1)) (PreH4 : (x1 <= 100)) (PreH5 : ((-100) <= y1)) (PreH6 : (y1 <= 100)) (PreH7 : ((-100) <= x2)) (PreH8 : (x2 <= 100)) (PreH9 : ((-100) <= y2)) (PreH10 : (y2 <= 100)) (PreH11 : (Pre x1 y1 x2 y2)) ,
  ((( &( "d" ) )) # Int |-> (retval))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.undef_full out 4)
|--
  “ ((x1 + retval) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (x1 + retval)) ”
)

noncomputable def solver_safety_wit_3_split_goal_1 : Prop :=
  forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (out : Int) (retval : Int) ,
forall (PreH1 : (retval = (Z.abs ((y1 - y2))))) (PreH2 : (x1 = x2)) (PreH3 : ((-100) <= x1)) (PreH4 : (x1 <= 100)) (PreH5 : ((-100) <= y1)) (PreH6 : (y1 <= 100)) (PreH7 : ((-100) <= x2)) (PreH8 : (x2 <= 100)) (PreH9 : ((-100) <= y2)) (PreH10 : (y2 <= 100)) (PreH11 : (Pre x1 y1 x2 y2)) ,
  ((( &( "d" ) )) # Int |-> (retval))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.undef_full out 4)
|--
  “ ((x1 + retval) <= INT_MAX) ”

noncomputable def solver_safety_wit_3_split_goal_2 : Prop :=
  forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (out : Int) (retval : Int) ,
forall (PreH1 : (retval = (Z.abs ((y1 - y2))))) (PreH2 : (x1 = x2)) (PreH3 : ((-100) <= x1)) (PreH4 : (x1 <= 100)) (PreH5 : ((-100) <= y1)) (PreH6 : (y1 <= 100)) (PreH7 : ((-100) <= x2)) (PreH8 : (x2 <= 100)) (PreH9 : ((-100) <= y2)) (PreH10 : (y2 <= 100)) (PreH11 : (Pre x1 y1 x2 y2)) ,
  ((( &( "d" ) )) # Int |-> (retval))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.undef_full out 4)
|--
  “ ((INT_MIN) <= (x1 + retval)) ”

noncomputable def solver_safety_wit_4 : Prop :=
  forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (out : Int) (retval : Int) ,
forall (PreH1 : (retval = (Z.abs ((y1 - y2))))) (PreH2 : (x1 = x2)) (PreH3 : ((-100) <= x1)) (PreH4 : (x1 <= 100)) (PreH5 : ((-100) <= y1)) (PreH6 : (y1 <= 100)) (PreH7 : ((-100) <= x2)) (PreH8 : (x2 <= 100)) (PreH9 : ((-100) <= y2)) (PreH10 : (y2 <= 100)) (PreH11 : (Pre x1 y1 x2 y2)) ,
  (((out + ((0 : Int) * sizeof(INT)))) # Int |-> ((x1 + retval)))
  ** (intArray.undef_seg out 1 4)
  ** ((( &( "d" ) )) # Int |-> (retval))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** ((( &( "out" ) )) # Ptr |-> (out))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_5 : Prop :=
  forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (out : Int) (retval : Int) ,
forall (PreH1 : (retval = (Z.abs ((y1 - y2))))) (PreH2 : (x1 = x2)) (PreH3 : ((-100) <= x1)) (PreH4 : (x1 <= 100)) (PreH5 : ((-100) <= y1)) (PreH6 : (y1 <= 100)) (PreH7 : ((-100) <= x2)) (PreH8 : (x2 <= 100)) (PreH9 : ((-100) <= y2)) (PreH10 : (y2 <= 100)) (PreH11 : (Pre x1 y1 x2 y2)) ,
  (((out + (1 * sizeof(INT)))) # Int |-> (y1))
  ** (intArray.undef_seg out (1 + 1) 4)
  ** (((out + ((0 : Int) * sizeof(INT)))) # Int |-> ((x1 + retval)))
  ** ((( &( "d" ) )) # Int |-> (retval))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** ((( &( "out" ) )) # Ptr |-> (out))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_6 : Prop :=
  forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (out : Int) (retval : Int) ,
forall (PreH1 : (retval = (Z.abs ((y1 - y2))))) (PreH2 : (x1 = x2)) (PreH3 : ((-100) <= x1)) (PreH4 : (x1 <= 100)) (PreH5 : ((-100) <= y1)) (PreH6 : (y1 <= 100)) (PreH7 : ((-100) <= x2)) (PreH8 : (x2 <= 100)) (PreH9 : ((-100) <= y2)) (PreH10 : (y2 <= 100)) (PreH11 : (Pre x1 y1 x2 y2)) ,
  (((out + (1 * sizeof(INT)))) # Int |-> (y1))
  ** (intArray.undef_seg out (1 + 1) 4)
  ** (((out + ((0 : Int) * sizeof(INT)))) # Int |-> ((x1 + retval)))
  ** ((( &( "d" ) )) # Int |-> (retval))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** ((( &( "out" ) )) # Ptr |-> (out))
|--
  “ ((x2 + retval) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (x2 + retval)) ”

noncomputable def solver_safety_wit_7 : Prop :=
  forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (out : Int) (retval : Int) ,
forall (PreH1 : (retval = (Z.abs ((y1 - y2))))) (PreH2 : (x1 = x2)) (PreH3 : ((-100) <= x1)) (PreH4 : (x1 <= 100)) (PreH5 : ((-100) <= y1)) (PreH6 : (y1 <= 100)) (PreH7 : ((-100) <= x2)) (PreH8 : (x2 <= 100)) (PreH9 : ((-100) <= y2)) (PreH10 : (y2 <= 100)) (PreH11 : (Pre x1 y1 x2 y2)) ,
  (intArray.undef_seg out ((1 + 1) + 1) 4)
  ** (((out + (2 * sizeof(INT)))) # Int |-> ((x2 + retval)))
  ** (((out + (1 * sizeof(INT)))) # Int |-> (y1))
  ** (((out + ((0 : Int) * sizeof(INT)))) # Int |-> ((x1 + retval)))
  ** ((( &( "d" ) )) # Int |-> (retval))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** ((( &( "out" ) )) # Ptr |-> (out))
|--
  “ (3 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 3) ”

noncomputable def solver_safety_wit_8 : Prop :=
  forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (out : Int) (retval : Int) ,
forall (PreH1 : (retval = (Z.abs ((y1 - y2))))) (PreH2 : (x1 = x2)) (PreH3 : ((-100) <= x1)) (PreH4 : (x1 <= 100)) (PreH5 : ((-100) <= y1)) (PreH6 : (y1 <= 100)) (PreH7 : ((-100) <= x2)) (PreH8 : (x2 <= 100)) (PreH9 : ((-100) <= y2)) (PreH10 : (y2 <= 100)) (PreH11 : (Pre x1 y1 x2 y2)) ,
  (intArray.undef_seg out (((1 + 1) + 1) + 1) 4)
  ** (((out + (3 * sizeof(INT)))) # Int |-> (y2))
  ** (((out + (2 * sizeof(INT)))) # Int |-> ((x2 + retval)))
  ** (((out + (1 * sizeof(INT)))) # Int |-> (y1))
  ** (((out + ((0 : Int) * sizeof(INT)))) # Int |-> ((x1 + retval)))
  ** ((( &( "d" ) )) # Int |-> (retval))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** ((( &( "out" ) )) # Ptr |-> (out))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_9 : Prop :=
  forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (out : Int) ,
forall (PreH1 : (y1 = y2)) (PreH2 : (x1 ≠ x2)) (PreH3 : ((-100) <= x1)) (PreH4 : (x1 <= 100)) (PreH5 : ((-100) <= y1)) (PreH6 : (y1 <= 100)) (PreH7 : ((-100) <= x2)) (PreH8 : (x2 <= 100)) (PreH9 : ((-100) <= y2)) (PreH10 : (y2 <= 100)) (PreH11 : (Pre x1 y1 x2 y2)) ,
  ((( &( "d" ) )) # Int |->_)
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.undef_full out 4)
|--
  “ ((x1 - x2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (x1 - x2)) ”

noncomputable def solver_safety_wit_10 : Prop :=
  forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (out : Int) (retval : Int) ,
forall (PreH1 : (retval = (Z.abs ((x1 - x2))))) (PreH2 : (y1 = y2)) (PreH3 : (x1 ≠ x2)) (PreH4 : ((-100) <= x1)) (PreH5 : (x1 <= 100)) (PreH6 : ((-100) <= y1)) (PreH7 : (y1 <= 100)) (PreH8 : ((-100) <= x2)) (PreH9 : (x2 <= 100)) (PreH10 : ((-100) <= y2)) (PreH11 : (y2 <= 100)) (PreH12 : (Pre x1 y1 x2 y2)) ,
  ((( &( "d" ) )) # Int |-> (retval))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.undef_full out 4)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_11 : Prop :=
  forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (out : Int) (retval : Int) ,
forall (PreH1 : (retval = (Z.abs ((x1 - x2))))) (PreH2 : (y1 = y2)) (PreH3 : (x1 ≠ x2)) (PreH4 : ((-100) <= x1)) (PreH5 : (x1 <= 100)) (PreH6 : ((-100) <= y1)) (PreH7 : (y1 <= 100)) (PreH8 : ((-100) <= x2)) (PreH9 : (x2 <= 100)) (PreH10 : ((-100) <= y2)) (PreH11 : (y2 <= 100)) (PreH12 : (Pre x1 y1 x2 y2)) ,
  (((out + ((0 : Int) * sizeof(INT)))) # Int |-> (x1))
  ** (intArray.undef_seg out 1 4)
  ** ((( &( "d" ) )) # Int |-> (retval))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** ((( &( "out" ) )) # Ptr |-> (out))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_12 : Prop :=
  (
forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (out : Int) (retval : Int) ,
forall (PreH1 : (retval = (Z.abs ((x1 - x2))))) (PreH2 : (y1 = y2)) (PreH3 : (x1 ≠ x2)) (PreH4 : ((-100) <= x1)) (PreH5 : (x1 <= 100)) (PreH6 : ((-100) <= y1)) (PreH7 : (y1 <= 100)) (PreH8 : ((-100) <= x2)) (PreH9 : (x2 <= 100)) (PreH10 : ((-100) <= y2)) (PreH11 : (y2 <= 100)) (PreH12 : (Pre x1 y1 x2 y2)) ,
  (((out + ((0 : Int) * sizeof(INT)))) # Int |-> (x1))
  ** (intArray.undef_seg out 1 4)
  ** ((( &( "d" ) )) # Int |-> (retval))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** ((( &( "out" ) )) # Ptr |-> (out))
|--
  “ ((y1 + retval) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (y1 + retval)) ”
) ∨
(
forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (out : Int) (retval : Int) ,
forall (PreH1 : (retval = (Z.abs ((x1 - x2))))) (PreH2 : (y1 = y2)) (PreH3 : (x1 ≠ x2)) (PreH4 : ((-100) <= x1)) (PreH5 : (x1 <= 100)) (PreH6 : ((-100) <= y1)) (PreH7 : (y1 <= 100)) (PreH8 : ((-100) <= x2)) (PreH9 : (x2 <= 100)) (PreH10 : ((-100) <= y2)) (PreH11 : (y2 <= 100)) (PreH12 : (Pre x1 y1 x2 y2)) ,
  (((out + ((0 : Int) * sizeof(INT)))) # Int |-> (x1))
  ** (intArray.undef_seg out 1 4)
  ** ((( &( "d" ) )) # Int |-> (retval))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** ((( &( "out" ) )) # Ptr |-> (out))
|--
  “ ((y1 + retval) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (y1 + retval)) ”
)

noncomputable def solver_safety_wit_12_split_goal_1 : Prop :=
  forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (out : Int) (retval : Int) ,
forall (PreH1 : (retval = (Z.abs ((x1 - x2))))) (PreH2 : (y1 = y2)) (PreH3 : (x1 ≠ x2)) (PreH4 : ((-100) <= x1)) (PreH5 : (x1 <= 100)) (PreH6 : ((-100) <= y1)) (PreH7 : (y1 <= 100)) (PreH8 : ((-100) <= x2)) (PreH9 : (x2 <= 100)) (PreH10 : ((-100) <= y2)) (PreH11 : (y2 <= 100)) (PreH12 : (Pre x1 y1 x2 y2)) ,
  (((out + ((0 : Int) * sizeof(INT)))) # Int |-> (x1))
  ** (intArray.undef_seg out 1 4)
  ** ((( &( "d" ) )) # Int |-> (retval))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** ((( &( "out" ) )) # Ptr |-> (out))
|--
  “ ((y1 + retval) <= INT_MAX) ”

noncomputable def solver_safety_wit_12_split_goal_2 : Prop :=
  forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (out : Int) (retval : Int) ,
forall (PreH1 : (retval = (Z.abs ((x1 - x2))))) (PreH2 : (y1 = y2)) (PreH3 : (x1 ≠ x2)) (PreH4 : ((-100) <= x1)) (PreH5 : (x1 <= 100)) (PreH6 : ((-100) <= y1)) (PreH7 : (y1 <= 100)) (PreH8 : ((-100) <= x2)) (PreH9 : (x2 <= 100)) (PreH10 : ((-100) <= y2)) (PreH11 : (y2 <= 100)) (PreH12 : (Pre x1 y1 x2 y2)) ,
  (((out + ((0 : Int) * sizeof(INT)))) # Int |-> (x1))
  ** (intArray.undef_seg out 1 4)
  ** ((( &( "d" ) )) # Int |-> (retval))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** ((( &( "out" ) )) # Ptr |-> (out))
|--
  “ ((INT_MIN) <= (y1 + retval)) ”

noncomputable def solver_safety_wit_13 : Prop :=
  forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (out : Int) (retval : Int) ,
forall (PreH1 : (retval = (Z.abs ((x1 - x2))))) (PreH2 : (y1 = y2)) (PreH3 : (x1 ≠ x2)) (PreH4 : ((-100) <= x1)) (PreH5 : (x1 <= 100)) (PreH6 : ((-100) <= y1)) (PreH7 : (y1 <= 100)) (PreH8 : ((-100) <= x2)) (PreH9 : (x2 <= 100)) (PreH10 : ((-100) <= y2)) (PreH11 : (y2 <= 100)) (PreH12 : (Pre x1 y1 x2 y2)) ,
  (((out + (1 * sizeof(INT)))) # Int |-> ((y1 + retval)))
  ** (intArray.undef_seg out (1 + 1) 4)
  ** (((out + ((0 : Int) * sizeof(INT)))) # Int |-> (x1))
  ** ((( &( "d" ) )) # Int |-> (retval))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** ((( &( "out" ) )) # Ptr |-> (out))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_14 : Prop :=
  forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (out : Int) (retval : Int) ,
forall (PreH1 : (retval = (Z.abs ((x1 - x2))))) (PreH2 : (y1 = y2)) (PreH3 : (x1 ≠ x2)) (PreH4 : ((-100) <= x1)) (PreH5 : (x1 <= 100)) (PreH6 : ((-100) <= y1)) (PreH7 : (y1 <= 100)) (PreH8 : ((-100) <= x2)) (PreH9 : (x2 <= 100)) (PreH10 : ((-100) <= y2)) (PreH11 : (y2 <= 100)) (PreH12 : (Pre x1 y1 x2 y2)) ,
  (intArray.undef_seg out ((1 + 1) + 1) 4)
  ** (((out + (2 * sizeof(INT)))) # Int |-> (x2))
  ** (((out + (1 * sizeof(INT)))) # Int |-> ((y1 + retval)))
  ** (((out + ((0 : Int) * sizeof(INT)))) # Int |-> (x1))
  ** ((( &( "d" ) )) # Int |-> (retval))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** ((( &( "out" ) )) # Ptr |-> (out))
|--
  “ (3 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 3) ”

noncomputable def solver_safety_wit_15 : Prop :=
  forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (out : Int) (retval : Int) ,
forall (PreH1 : (retval = (Z.abs ((x1 - x2))))) (PreH2 : (y1 = y2)) (PreH3 : (x1 ≠ x2)) (PreH4 : ((-100) <= x1)) (PreH5 : (x1 <= 100)) (PreH6 : ((-100) <= y1)) (PreH7 : (y1 <= 100)) (PreH8 : ((-100) <= x2)) (PreH9 : (x2 <= 100)) (PreH10 : ((-100) <= y2)) (PreH11 : (y2 <= 100)) (PreH12 : (Pre x1 y1 x2 y2)) ,
  (intArray.undef_seg out ((1 + 1) + 1) 4)
  ** (((out + (2 * sizeof(INT)))) # Int |-> (x2))
  ** (((out + (1 * sizeof(INT)))) # Int |-> ((y1 + retval)))
  ** (((out + ((0 : Int) * sizeof(INT)))) # Int |-> (x1))
  ** ((( &( "d" ) )) # Int |-> (retval))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** ((( &( "out" ) )) # Ptr |-> (out))
|--
  “ ((y2 + retval) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (y2 + retval)) ”

noncomputable def solver_safety_wit_16 : Prop :=
  forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (out : Int) (retval : Int) ,
forall (PreH1 : (retval = (Z.abs ((x1 - x2))))) (PreH2 : (y1 = y2)) (PreH3 : (x1 ≠ x2)) (PreH4 : ((-100) <= x1)) (PreH5 : (x1 <= 100)) (PreH6 : ((-100) <= y1)) (PreH7 : (y1 <= 100)) (PreH8 : ((-100) <= x2)) (PreH9 : (x2 <= 100)) (PreH10 : ((-100) <= y2)) (PreH11 : (y2 <= 100)) (PreH12 : (Pre x1 y1 x2 y2)) ,
  (intArray.undef_seg out (((1 + 1) + 1) + 1) 4)
  ** (((out + (3 * sizeof(INT)))) # Int |-> ((y2 + retval)))
  ** (((out + (2 * sizeof(INT)))) # Int |-> (x2))
  ** (((out + (1 * sizeof(INT)))) # Int |-> ((y1 + retval)))
  ** (((out + ((0 : Int) * sizeof(INT)))) # Int |-> (x1))
  ** ((( &( "d" ) )) # Int |-> (retval))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** ((( &( "out" ) )) # Ptr |-> (out))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_17 : Prop :=
  forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (out : Int) ,
forall (PreH1 : (y1 ≠ y2)) (PreH2 : (x1 ≠ x2)) (PreH3 : ((-100) <= x1)) (PreH4 : (x1 <= 100)) (PreH5 : ((-100) <= y1)) (PreH6 : (y1 <= 100)) (PreH7 : ((-100) <= x2)) (PreH8 : (x2 <= 100)) (PreH9 : ((-100) <= y2)) (PreH10 : (y2 <= 100)) (PreH11 : (Pre x1 y1 x2 y2)) ,
  ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.undef_full out 4)
|--
  “ ((x1 - x2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (x1 - x2)) ”

noncomputable def solver_safety_wit_18 : Prop :=
  forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (out : Int) (retval : Int) ,
forall (PreH1 : (retval = (Z.abs ((x1 - x2))))) (PreH2 : (y1 ≠ y2)) (PreH3 : (x1 ≠ x2)) (PreH4 : ((-100) <= x1)) (PreH5 : (x1 <= 100)) (PreH6 : ((-100) <= y1)) (PreH7 : (y1 <= 100)) (PreH8 : ((-100) <= x2)) (PreH9 : (x2 <= 100)) (PreH10 : ((-100) <= y2)) (PreH11 : (y2 <= 100)) (PreH12 : (Pre x1 y1 x2 y2)) ,
  ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.undef_full out 4)
|--
  “ ((y1 - y2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (y1 - y2)) ”

noncomputable def solver_safety_wit_19 : Prop :=
  forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (out : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval = retval_2)) (PreH2 : (retval_2 = (Z.abs ((y1 - y2))))) (PreH3 : (retval = (Z.abs ((x1 - x2))))) (PreH4 : (y1 ≠ y2)) (PreH5 : (x1 ≠ x2)) (PreH6 : ((-100) <= x1)) (PreH7 : (x1 <= 100)) (PreH8 : ((-100) <= y1)) (PreH9 : (y1 <= 100)) (PreH10 : ((-100) <= x2)) (PreH11 : (x2 <= 100)) (PreH12 : ((-100) <= y2)) (PreH13 : (y2 <= 100)) (PreH14 : (Pre x1 y1 x2 y2)) ,
  ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.undef_full out 4)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_20 : Prop :=
  forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (out : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval = retval_2)) (PreH2 : (retval_2 = (Z.abs ((y1 - y2))))) (PreH3 : (retval = (Z.abs ((x1 - x2))))) (PreH4 : (y1 ≠ y2)) (PreH5 : (x1 ≠ x2)) (PreH6 : ((-100) <= x1)) (PreH7 : (x1 <= 100)) (PreH8 : ((-100) <= y1)) (PreH9 : (y1 <= 100)) (PreH10 : ((-100) <= x2)) (PreH11 : (x2 <= 100)) (PreH12 : ((-100) <= y2)) (PreH13 : (y2 <= 100)) (PreH14 : (Pre x1 y1 x2 y2)) ,
  (((out + ((0 : Int) * sizeof(INT)))) # Int |-> (x1))
  ** (intArray.undef_seg out 1 4)
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** ((( &( "out" ) )) # Ptr |-> (out))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_21 : Prop :=
  forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (out : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval = retval_2)) (PreH2 : (retval_2 = (Z.abs ((y1 - y2))))) (PreH3 : (retval = (Z.abs ((x1 - x2))))) (PreH4 : (y1 ≠ y2)) (PreH5 : (x1 ≠ x2)) (PreH6 : ((-100) <= x1)) (PreH7 : (x1 <= 100)) (PreH8 : ((-100) <= y1)) (PreH9 : (y1 <= 100)) (PreH10 : ((-100) <= x2)) (PreH11 : (x2 <= 100)) (PreH12 : ((-100) <= y2)) (PreH13 : (y2 <= 100)) (PreH14 : (Pre x1 y1 x2 y2)) ,
  (((out + (1 * sizeof(INT)))) # Int |-> (y2))
  ** (intArray.undef_seg out (1 + 1) 4)
  ** (((out + ((0 : Int) * sizeof(INT)))) # Int |-> (x1))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** ((( &( "out" ) )) # Ptr |-> (out))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_22 : Prop :=
  forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (out : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval = retval_2)) (PreH2 : (retval_2 = (Z.abs ((y1 - y2))))) (PreH3 : (retval = (Z.abs ((x1 - x2))))) (PreH4 : (y1 ≠ y2)) (PreH5 : (x1 ≠ x2)) (PreH6 : ((-100) <= x1)) (PreH7 : (x1 <= 100)) (PreH8 : ((-100) <= y1)) (PreH9 : (y1 <= 100)) (PreH10 : ((-100) <= x2)) (PreH11 : (x2 <= 100)) (PreH12 : ((-100) <= y2)) (PreH13 : (y2 <= 100)) (PreH14 : (Pre x1 y1 x2 y2)) ,
  (intArray.undef_seg out ((1 + 1) + 1) 4)
  ** (((out + (2 * sizeof(INT)))) # Int |-> (x2))
  ** (((out + (1 * sizeof(INT)))) # Int |-> (y2))
  ** (((out + ((0 : Int) * sizeof(INT)))) # Int |-> (x1))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** ((( &( "out" ) )) # Ptr |-> (out))
|--
  “ (3 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 3) ”

noncomputable def solver_safety_wit_23 : Prop :=
  forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (out : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval = retval_2)) (PreH2 : (retval_2 = (Z.abs ((y1 - y2))))) (PreH3 : (retval = (Z.abs ((x1 - x2))))) (PreH4 : (y1 ≠ y2)) (PreH5 : (x1 ≠ x2)) (PreH6 : ((-100) <= x1)) (PreH7 : (x1 <= 100)) (PreH8 : ((-100) <= y1)) (PreH9 : (y1 <= 100)) (PreH10 : ((-100) <= x2)) (PreH11 : (x2 <= 100)) (PreH12 : ((-100) <= y2)) (PreH13 : (y2 <= 100)) (PreH14 : (Pre x1 y1 x2 y2)) ,
  (intArray.undef_seg out (((1 + 1) + 1) + 1) 4)
  ** (((out + (3 * sizeof(INT)))) # Int |-> (y1))
  ** (((out + (2 * sizeof(INT)))) # Int |-> (x2))
  ** (((out + (1 * sizeof(INT)))) # Int |-> (y2))
  ** (((out + ((0 : Int) * sizeof(INT)))) # Int |-> (x1))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** ((( &( "out" ) )) # Ptr |-> (out))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_24 : Prop :=
  forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (out : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval ≠ retval_2)) (PreH2 : (retval_2 = (Z.abs ((y1 - y2))))) (PreH3 : (retval = (Z.abs ((x1 - x2))))) (PreH4 : (y1 ≠ y2)) (PreH5 : (x1 ≠ x2)) (PreH6 : ((-100) <= x1)) (PreH7 : (x1 <= 100)) (PreH8 : ((-100) <= y1)) (PreH9 : (y1 <= 100)) (PreH10 : ((-100) <= x2)) (PreH11 : (x2 <= 100)) (PreH12 : ((-100) <= y2)) (PreH13 : (y2 <= 100)) (PreH14 : (Pre x1 y1 x2 y2)) ,
  ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.undef_full out 4)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_return_wit_1 : Prop :=
  (
forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (out : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval ≠ retval_2)) (PreH2 : (retval_2 = (Z.abs ((y1 - y2))))) (PreH3 : (retval = (Z.abs ((x1 - x2))))) (PreH4 : (y1 ≠ y2)) (PreH5 : (x1 ≠ x2)) (PreH6 : ((-100) <= x1)) (PreH7 : (x1 <= 100)) (PreH8 : ((-100) <= y1)) (PreH9 : (y1 <= 100)) (PreH10 : ((-100) <= x2)) (PreH11 : (x2 <= 100)) (PreH12 : ((-100) <= y2)) (PreH13 : (y2 <= 100)) (PreH14 : (Pre x1 y1 x2 y2)) ,
  (intArray.undef_full out 4)
|--
  “ ((0 : Int) = (0 : Int)) ” &&
  “ (NoCompletion x1 y1 x2 y2) ”
  &&  (intArray.undef_full out 4)
) ∨
(
forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval ≠ retval_2)) (PreH2 : (retval_2 = (Z.abs ((y1 - y2))))) (PreH3 : (retval = (Z.abs ((x1 - x2))))) (PreH4 : (y1 ≠ y2)) (PreH5 : (x1 ≠ x2)) (PreH6 : ((-100) <= x1)) (PreH7 : (x1 <= 100)) (PreH8 : ((-100) <= y1)) (PreH9 : (y1 <= 100)) (PreH10 : ((-100) <= x2)) (PreH11 : (x2 <= 100)) (PreH12 : ((-100) <= y2)) (PreH13 : (y2 <= 100)) (PreH14 : (Pre x1 y1 x2 y2)) ,
  TT && emp 
|--
  “ (NoCompletion x1 y1 x2 y2) ”
  &&  emp
)

noncomputable def solver_return_wit_1_split_goal_1 : Prop :=
  forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval ≠ retval_2)) (PreH2 : (retval_2 = (Z.abs ((y1 - y2))))) (PreH3 : (retval = (Z.abs ((x1 - x2))))) (PreH4 : (y1 ≠ y2)) (PreH5 : (x1 ≠ x2)) (PreH6 : ((-100) <= x1)) (PreH7 : (x1 <= 100)) (PreH8 : ((-100) <= y1)) (PreH9 : (y1 <= 100)) (PreH10 : ((-100) <= x2)) (PreH11 : (x2 <= 100)) (PreH12 : ((-100) <= y2)) (PreH13 : (y2 <= 100)) (PreH14 : (Pre x1 y1 x2 y2)) ,
  (NoCompletion x1 y1 x2 y2)

noncomputable def solver_return_wit_2 : Prop :=
  (
forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (out : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval = retval_2)) (PreH2 : (retval_2 = (Z.abs ((y1 - y2))))) (PreH3 : (retval = (Z.abs ((x1 - x2))))) (PreH4 : (y1 ≠ y2)) (PreH5 : (x1 ≠ x2)) (PreH6 : ((-100) <= x1)) (PreH7 : (x1 <= 100)) (PreH8 : ((-100) <= y1)) (PreH9 : (y1 <= 100)) (PreH10 : ((-100) <= x2)) (PreH11 : (x2 <= 100)) (PreH12 : ((-100) <= y2)) (PreH13 : (y2 <= 100)) (PreH14 : (Pre x1 y1 x2 y2)) ,
  (intArray.undef_seg out (((1 + 1) + 1) + 1) 4)
  ** (((out + (3 * sizeof(INT)))) # Int |-> (y1))
  ** (((out + (2 * sizeof(INT)))) # Int |-> (x2))
  ** (((out + (1 * sizeof(INT)))) # Int |-> (y2))
  ** (((out + ((0 : Int) * sizeof(INT)))) # Int |-> (x1))
|--
  EX x3 : Int, EX y3 : Int, EX x4 : Int, EX y4 : Int,
  “ (1 = 1) ” &&
  “ (CompletesSquare x1 y1 x2 y2 x3 y3 x4 y4) ”
  &&  (intArray.full out 4 (x3 :: (y3 :: (x4 :: (y4 :: (@List.nil Int))))))
) ∨
(
forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (out : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (x1 <= INT_MAX)) (PreH2 : (y2 <= INT_MAX)) (PreH3 : (x2 <= INT_MAX)) (PreH4 : (y1 <= INT_MAX)) (PreH5 : (x1 >= INT_MIN)) (PreH6 : (y2 >= INT_MIN)) (PreH7 : (x2 >= INT_MIN)) (PreH8 : (y1 >= INT_MIN)) (PreH9 : (retval = retval_2)) (PreH10 : (retval_2 = (Z.abs ((y1 - y2))))) (PreH11 : (retval = (Z.abs ((x1 - x2))))) (PreH12 : (y1 ≠ y2)) (PreH13 : (x1 ≠ x2)) (PreH14 : ((-100) <= x1)) (PreH15 : (x1 <= 100)) (PreH16 : ((-100) <= y1)) (PreH17 : (y1 <= 100)) (PreH18 : ((-100) <= x2)) (PreH19 : (x2 <= 100)) (PreH20 : ((-100) <= y2)) (PreH21 : (y2 <= 100)) (PreH22 : (Pre x1 y1 x2 y2)) ,
  (((out + (3 * sizeof(INT)))) # Int |-> (y1))
  ** (((out + (2 * sizeof(INT)))) # Int |-> (x2))
  ** (((out + (1 * sizeof(INT)))) # Int |-> (y2))
  ** (((out + ((0 : Int) * sizeof(INT)))) # Int |-> (x1))
|--
  EX x3 : Int, EX y3 : Int, EX x4 : Int, EX y4 : Int,
  “ (CompletesSquare x1 y1 x2 y2 x3 y3 x4 y4) ”
  &&  (intArray.full out 4 (x3 :: (y3 :: (x4 :: (y4 :: (@List.nil Int))))))
)

noncomputable def solver_return_wit_3 : Prop :=
  (
forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (out : Int) (retval : Int) ,
forall (PreH1 : (retval = (Z.abs ((x1 - x2))))) (PreH2 : (y1 = y2)) (PreH3 : (x1 ≠ x2)) (PreH4 : ((-100) <= x1)) (PreH5 : (x1 <= 100)) (PreH6 : ((-100) <= y1)) (PreH7 : (y1 <= 100)) (PreH8 : ((-100) <= x2)) (PreH9 : (x2 <= 100)) (PreH10 : ((-100) <= y2)) (PreH11 : (y2 <= 100)) (PreH12 : (Pre x1 y1 x2 y2)) ,
  (intArray.undef_seg out (((1 + 1) + 1) + 1) 4)
  ** (((out + (3 * sizeof(INT)))) # Int |-> ((y2 + retval)))
  ** (((out + (2 * sizeof(INT)))) # Int |-> (x2))
  ** (((out + (1 * sizeof(INT)))) # Int |-> ((y1 + retval)))
  ** (((out + ((0 : Int) * sizeof(INT)))) # Int |-> (x1))
|--
  EX x3 : Int, EX y3 : Int, EX x4 : Int, EX y4 : Int,
  “ (1 = 1) ” &&
  “ (CompletesSquare x1 y1 x2 y2 x3 y3 x4 y4) ”
  &&  (intArray.full out 4 (x3 :: (y3 :: (x4 :: (y4 :: (@List.nil Int))))))
) ∨
(
forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (out : Int) (retval : Int) ,
forall (PreH1 : (x1 <= INT_MAX)) (PreH2 : ((y1 + retval) <= INT_MAX)) (PreH3 : (x2 <= INT_MAX)) (PreH4 : ((y2 + retval) <= INT_MAX)) (PreH5 : (x1 >= INT_MIN)) (PreH6 : ((y1 + retval) >= INT_MIN)) (PreH7 : (x2 >= INT_MIN)) (PreH8 : ((y2 + retval) >= INT_MIN)) (PreH9 : (retval = (Z.abs ((x1 - x2))))) (PreH10 : (y1 = y2)) (PreH11 : (x1 ≠ x2)) (PreH12 : ((-100) <= x1)) (PreH13 : (x1 <= 100)) (PreH14 : ((-100) <= y1)) (PreH15 : (y1 <= 100)) (PreH16 : ((-100) <= x2)) (PreH17 : (x2 <= 100)) (PreH18 : ((-100) <= y2)) (PreH19 : (y2 <= 100)) (PreH20 : (Pre x1 y1 x2 y2)) ,
  (((out + (3 * sizeof(INT)))) # Int |-> ((y2 + retval)))
  ** (((out + (2 * sizeof(INT)))) # Int |-> (x2))
  ** (((out + (1 * sizeof(INT)))) # Int |-> ((y1 + retval)))
  ** (((out + ((0 : Int) * sizeof(INT)))) # Int |-> (x1))
|--
  EX x3 : Int, EX y3 : Int, EX x4 : Int, EX y4 : Int,
  “ (CompletesSquare x1 y1 x2 y2 x3 y3 x4 y4) ”
  &&  (intArray.full out 4 (x3 :: (y3 :: (x4 :: (y4 :: (@List.nil Int))))))
)

noncomputable def solver_return_wit_4 : Prop :=
  (
forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (out : Int) (retval : Int) ,
forall (PreH1 : (retval = (Z.abs ((y1 - y2))))) (PreH2 : (x1 = x2)) (PreH3 : ((-100) <= x1)) (PreH4 : (x1 <= 100)) (PreH5 : ((-100) <= y1)) (PreH6 : (y1 <= 100)) (PreH7 : ((-100) <= x2)) (PreH8 : (x2 <= 100)) (PreH9 : ((-100) <= y2)) (PreH10 : (y2 <= 100)) (PreH11 : (Pre x1 y1 x2 y2)) ,
  (intArray.undef_seg out (((1 + 1) + 1) + 1) 4)
  ** (((out + (3 * sizeof(INT)))) # Int |-> (y2))
  ** (((out + (2 * sizeof(INT)))) # Int |-> ((x2 + retval)))
  ** (((out + (1 * sizeof(INT)))) # Int |-> (y1))
  ** (((out + ((0 : Int) * sizeof(INT)))) # Int |-> ((x1 + retval)))
|--
  EX x3 : Int, EX y3 : Int, EX x4 : Int, EX y4 : Int,
  “ (1 = 1) ” &&
  “ (CompletesSquare x1 y1 x2 y2 x3 y3 x4 y4) ”
  &&  (intArray.full out 4 (x3 :: (y3 :: (x4 :: (y4 :: (@List.nil Int))))))
) ∨
(
forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (out : Int) (retval : Int) ,
forall (PreH1 : ((x1 + retval) <= INT_MAX)) (PreH2 : (y1 <= INT_MAX)) (PreH3 : ((x2 + retval) <= INT_MAX)) (PreH4 : (y2 <= INT_MAX)) (PreH5 : ((x1 + retval) >= INT_MIN)) (PreH6 : (y1 >= INT_MIN)) (PreH7 : ((x2 + retval) >= INT_MIN)) (PreH8 : (y2 >= INT_MIN)) (PreH9 : (retval = (Z.abs ((y1 - y2))))) (PreH10 : (x1 = x2)) (PreH11 : ((-100) <= x1)) (PreH12 : (x1 <= 100)) (PreH13 : ((-100) <= y1)) (PreH14 : (y1 <= 100)) (PreH15 : ((-100) <= x2)) (PreH16 : (x2 <= 100)) (PreH17 : ((-100) <= y2)) (PreH18 : (y2 <= 100)) (PreH19 : (Pre x1 y1 x2 y2)) ,
  (((out + (3 * sizeof(INT)))) # Int |-> (y2))
  ** (((out + (2 * sizeof(INT)))) # Int |-> ((x2 + retval)))
  ** (((out + (1 * sizeof(INT)))) # Int |-> (y1))
  ** (((out + ((0 : Int) * sizeof(INT)))) # Int |-> ((x1 + retval)))
|--
  EX x3 : Int, EX y3 : Int, EX x4 : Int, EX y4 : Int,
  “ (CompletesSquare x1 y1 x2 y2 x3 y3 x4 y4) ”
  &&  (intArray.full out 4 (x3 :: (y3 :: (x4 :: (y4 :: (@List.nil Int))))))
)

noncomputable def solver_partial_solve_wit_1 : Prop :=
  forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (out : Int) ,
forall (PreH1 : (x1 = x2)) (PreH2 : ((-100) <= x1)) (PreH3 : (x1 <= 100)) (PreH4 : ((-100) <= y1)) (PreH5 : (y1 <= 100)) (PreH6 : ((-100) <= x2)) (PreH7 : (x2 <= 100)) (PreH8 : ((-100) <= y2)) (PreH9 : (y2 <= 100)) (PreH10 : (Pre x1 y1 x2 y2)) ,
  (intArray.undef_full out 4)
|--
  “ ((-200) <= (y1 - y2)) ” &&
  “ ((y1 - y2) <= 200) ” &&
  “ (x1 = x2) ” &&
  “ ((-100) <= x1) ” &&
  “ (x1 <= 100) ” &&
  “ ((-100) <= y1) ” &&
  “ (y1 <= 100) ” &&
  “ ((-100) <= x2) ” &&
  “ (x2 <= 100) ” &&
  “ ((-100) <= y2) ” &&
  “ (y2 <= 100) ” &&
  “ (Pre x1 y1 x2 y2) ”
  &&  (intArray.undef_full out 4)

noncomputable def solver_partial_solve_wit_2 : Prop :=
  forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (out : Int) (retval : Int) ,
forall (PreH1 : (retval = (Z.abs ((y1 - y2))))) (PreH2 : (x1 = x2)) (PreH3 : ((-100) <= x1)) (PreH4 : (x1 <= 100)) (PreH5 : ((-100) <= y1)) (PreH6 : (y1 <= 100)) (PreH7 : ((-100) <= x2)) (PreH8 : (x2 <= 100)) (PreH9 : ((-100) <= y2)) (PreH10 : (y2 <= 100)) (PreH11 : (Pre x1 y1 x2 y2)) ,
  (intArray.undef_full out 4)
|--
  “ (retval = (Z.abs ((y1 - y2)))) ” &&
  “ (x1 = x2) ” &&
  “ ((-100) <= x1) ” &&
  “ (x1 <= 100) ” &&
  “ ((-100) <= y1) ” &&
  “ (y1 <= 100) ” &&
  “ ((-100) <= x2) ” &&
  “ (x2 <= 100) ” &&
  “ ((-100) <= y2) ” &&
  “ (y2 <= 100) ” &&
  “ (Pre x1 y1 x2 y2) ”
  &&  (((out + ((0 : Int) * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg out 1 4)

noncomputable def solver_partial_solve_wit_3 : Prop :=
  forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (out : Int) (retval : Int) ,
forall (PreH1 : (retval = (Z.abs ((y1 - y2))))) (PreH2 : (x1 = x2)) (PreH3 : ((-100) <= x1)) (PreH4 : (x1 <= 100)) (PreH5 : ((-100) <= y1)) (PreH6 : (y1 <= 100)) (PreH7 : ((-100) <= x2)) (PreH8 : (x2 <= 100)) (PreH9 : ((-100) <= y2)) (PreH10 : (y2 <= 100)) (PreH11 : (Pre x1 y1 x2 y2)) ,
  (((out + ((0 : Int) * sizeof(INT)))) # Int |-> ((x1 + retval)))
  ** (intArray.undef_seg out 1 4)
|--
  “ (retval = (Z.abs ((y1 - y2)))) ” &&
  “ (x1 = x2) ” &&
  “ ((-100) <= x1) ” &&
  “ (x1 <= 100) ” &&
  “ ((-100) <= y1) ” &&
  “ (y1 <= 100) ” &&
  “ ((-100) <= x2) ” &&
  “ (x2 <= 100) ” &&
  “ ((-100) <= y2) ” &&
  “ (y2 <= 100) ” &&
  “ (Pre x1 y1 x2 y2) ”
  &&  (((out + (1 * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg out (1 + 1) 4)
  ** (((out + ((0 : Int) * sizeof(INT)))) # Int |-> ((x1 + retval)))

noncomputable def solver_partial_solve_wit_4 : Prop :=
  forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (out : Int) (retval : Int) ,
forall (PreH1 : (retval = (Z.abs ((y1 - y2))))) (PreH2 : (x1 = x2)) (PreH3 : ((-100) <= x1)) (PreH4 : (x1 <= 100)) (PreH5 : ((-100) <= y1)) (PreH6 : (y1 <= 100)) (PreH7 : ((-100) <= x2)) (PreH8 : (x2 <= 100)) (PreH9 : ((-100) <= y2)) (PreH10 : (y2 <= 100)) (PreH11 : (Pre x1 y1 x2 y2)) ,
  (((out + (1 * sizeof(INT)))) # Int |-> (y1))
  ** (intArray.undef_seg out (1 + 1) 4)
  ** (((out + ((0 : Int) * sizeof(INT)))) # Int |-> ((x1 + retval)))
|--
  “ (retval = (Z.abs ((y1 - y2)))) ” &&
  “ (x1 = x2) ” &&
  “ ((-100) <= x1) ” &&
  “ (x1 <= 100) ” &&
  “ ((-100) <= y1) ” &&
  “ (y1 <= 100) ” &&
  “ ((-100) <= x2) ” &&
  “ (x2 <= 100) ” &&
  “ ((-100) <= y2) ” &&
  “ (y2 <= 100) ” &&
  “ (Pre x1 y1 x2 y2) ”
  &&  (((out + (2 * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_missing_i out 2 (1 + 1) 4)
  ** (((out + (1 * sizeof(INT)))) # Int |-> (y1))
  ** (((out + ((0 : Int) * sizeof(INT)))) # Int |-> ((x1 + retval)))

noncomputable def solver_partial_solve_wit_5 : Prop :=
  forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (out : Int) (retval : Int) ,
forall (PreH1 : (retval = (Z.abs ((y1 - y2))))) (PreH2 : (x1 = x2)) (PreH3 : ((-100) <= x1)) (PreH4 : (x1 <= 100)) (PreH5 : ((-100) <= y1)) (PreH6 : (y1 <= 100)) (PreH7 : ((-100) <= x2)) (PreH8 : (x2 <= 100)) (PreH9 : ((-100) <= y2)) (PreH10 : (y2 <= 100)) (PreH11 : (Pre x1 y1 x2 y2)) ,
  (intArray.undef_seg out ((1 + 1) + 1) 4)
  ** (((out + (2 * sizeof(INT)))) # Int |-> ((x2 + retval)))
  ** (((out + (1 * sizeof(INT)))) # Int |-> (y1))
  ** (((out + ((0 : Int) * sizeof(INT)))) # Int |-> ((x1 + retval)))
|--
  “ (retval = (Z.abs ((y1 - y2)))) ” &&
  “ (x1 = x2) ” &&
  “ ((-100) <= x1) ” &&
  “ (x1 <= 100) ” &&
  “ ((-100) <= y1) ” &&
  “ (y1 <= 100) ” &&
  “ ((-100) <= x2) ” &&
  “ (x2 <= 100) ” &&
  “ ((-100) <= y2) ” &&
  “ (y2 <= 100) ” &&
  “ (Pre x1 y1 x2 y2) ”
  &&  (((out + (3 * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_missing_i out 3 ((1 + 1) + 1) 4)
  ** (((out + (2 * sizeof(INT)))) # Int |-> ((x2 + retval)))
  ** (((out + (1 * sizeof(INT)))) # Int |-> (y1))
  ** (((out + ((0 : Int) * sizeof(INT)))) # Int |-> ((x1 + retval)))

noncomputable def solver_partial_solve_wit_6 : Prop :=
  forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (out : Int) ,
forall (PreH1 : (y1 = y2)) (PreH2 : (x1 ≠ x2)) (PreH3 : ((-100) <= x1)) (PreH4 : (x1 <= 100)) (PreH5 : ((-100) <= y1)) (PreH6 : (y1 <= 100)) (PreH7 : ((-100) <= x2)) (PreH8 : (x2 <= 100)) (PreH9 : ((-100) <= y2)) (PreH10 : (y2 <= 100)) (PreH11 : (Pre x1 y1 x2 y2)) ,
  (intArray.undef_full out 4)
|--
  “ ((-200) <= (x1 - x2)) ” &&
  “ ((x1 - x2) <= 200) ” &&
  “ (y1 = y2) ” &&
  “ (x1 ≠ x2) ” &&
  “ ((-100) <= x1) ” &&
  “ (x1 <= 100) ” &&
  “ ((-100) <= y1) ” &&
  “ (y1 <= 100) ” &&
  “ ((-100) <= x2) ” &&
  “ (x2 <= 100) ” &&
  “ ((-100) <= y2) ” &&
  “ (y2 <= 100) ” &&
  “ (Pre x1 y1 x2 y2) ”
  &&  (intArray.undef_full out 4)

noncomputable def solver_partial_solve_wit_7 : Prop :=
  forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (out : Int) (retval : Int) ,
forall (PreH1 : (retval = (Z.abs ((x1 - x2))))) (PreH2 : (y1 = y2)) (PreH3 : (x1 ≠ x2)) (PreH4 : ((-100) <= x1)) (PreH5 : (x1 <= 100)) (PreH6 : ((-100) <= y1)) (PreH7 : (y1 <= 100)) (PreH8 : ((-100) <= x2)) (PreH9 : (x2 <= 100)) (PreH10 : ((-100) <= y2)) (PreH11 : (y2 <= 100)) (PreH12 : (Pre x1 y1 x2 y2)) ,
  (intArray.undef_full out 4)
|--
  “ (retval = (Z.abs ((x1 - x2)))) ” &&
  “ (y1 = y2) ” &&
  “ (x1 ≠ x2) ” &&
  “ ((-100) <= x1) ” &&
  “ (x1 <= 100) ” &&
  “ ((-100) <= y1) ” &&
  “ (y1 <= 100) ” &&
  “ ((-100) <= x2) ” &&
  “ (x2 <= 100) ” &&
  “ ((-100) <= y2) ” &&
  “ (y2 <= 100) ” &&
  “ (Pre x1 y1 x2 y2) ”
  &&  (((out + ((0 : Int) * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg out 1 4)

noncomputable def solver_partial_solve_wit_8 : Prop :=
  forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (out : Int) (retval : Int) ,
forall (PreH1 : (retval = (Z.abs ((x1 - x2))))) (PreH2 : (y1 = y2)) (PreH3 : (x1 ≠ x2)) (PreH4 : ((-100) <= x1)) (PreH5 : (x1 <= 100)) (PreH6 : ((-100) <= y1)) (PreH7 : (y1 <= 100)) (PreH8 : ((-100) <= x2)) (PreH9 : (x2 <= 100)) (PreH10 : ((-100) <= y2)) (PreH11 : (y2 <= 100)) (PreH12 : (Pre x1 y1 x2 y2)) ,
  (((out + ((0 : Int) * sizeof(INT)))) # Int |-> (x1))
  ** (intArray.undef_seg out 1 4)
|--
  “ (retval = (Z.abs ((x1 - x2)))) ” &&
  “ (y1 = y2) ” &&
  “ (x1 ≠ x2) ” &&
  “ ((-100) <= x1) ” &&
  “ (x1 <= 100) ” &&
  “ ((-100) <= y1) ” &&
  “ (y1 <= 100) ” &&
  “ ((-100) <= x2) ” &&
  “ (x2 <= 100) ” &&
  “ ((-100) <= y2) ” &&
  “ (y2 <= 100) ” &&
  “ (Pre x1 y1 x2 y2) ”
  &&  (((out + (1 * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg out (1 + 1) 4)
  ** (((out + ((0 : Int) * sizeof(INT)))) # Int |-> (x1))

noncomputable def solver_partial_solve_wit_9 : Prop :=
  forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (out : Int) (retval : Int) ,
forall (PreH1 : (retval = (Z.abs ((x1 - x2))))) (PreH2 : (y1 = y2)) (PreH3 : (x1 ≠ x2)) (PreH4 : ((-100) <= x1)) (PreH5 : (x1 <= 100)) (PreH6 : ((-100) <= y1)) (PreH7 : (y1 <= 100)) (PreH8 : ((-100) <= x2)) (PreH9 : (x2 <= 100)) (PreH10 : ((-100) <= y2)) (PreH11 : (y2 <= 100)) (PreH12 : (Pre x1 y1 x2 y2)) ,
  (((out + (1 * sizeof(INT)))) # Int |-> ((y1 + retval)))
  ** (intArray.undef_seg out (1 + 1) 4)
  ** (((out + ((0 : Int) * sizeof(INT)))) # Int |-> (x1))
|--
  “ (retval = (Z.abs ((x1 - x2)))) ” &&
  “ (y1 = y2) ” &&
  “ (x1 ≠ x2) ” &&
  “ ((-100) <= x1) ” &&
  “ (x1 <= 100) ” &&
  “ ((-100) <= y1) ” &&
  “ (y1 <= 100) ” &&
  “ ((-100) <= x2) ” &&
  “ (x2 <= 100) ” &&
  “ ((-100) <= y2) ” &&
  “ (y2 <= 100) ” &&
  “ (Pre x1 y1 x2 y2) ”
  &&  (((out + (2 * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_missing_i out 2 (1 + 1) 4)
  ** (((out + (1 * sizeof(INT)))) # Int |-> ((y1 + retval)))
  ** (((out + ((0 : Int) * sizeof(INT)))) # Int |-> (x1))

noncomputable def solver_partial_solve_wit_10 : Prop :=
  forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (out : Int) (retval : Int) ,
forall (PreH1 : (retval = (Z.abs ((x1 - x2))))) (PreH2 : (y1 = y2)) (PreH3 : (x1 ≠ x2)) (PreH4 : ((-100) <= x1)) (PreH5 : (x1 <= 100)) (PreH6 : ((-100) <= y1)) (PreH7 : (y1 <= 100)) (PreH8 : ((-100) <= x2)) (PreH9 : (x2 <= 100)) (PreH10 : ((-100) <= y2)) (PreH11 : (y2 <= 100)) (PreH12 : (Pre x1 y1 x2 y2)) ,
  (intArray.undef_seg out ((1 + 1) + 1) 4)
  ** (((out + (2 * sizeof(INT)))) # Int |-> (x2))
  ** (((out + (1 * sizeof(INT)))) # Int |-> ((y1 + retval)))
  ** (((out + ((0 : Int) * sizeof(INT)))) # Int |-> (x1))
|--
  “ (retval = (Z.abs ((x1 - x2)))) ” &&
  “ (y1 = y2) ” &&
  “ (x1 ≠ x2) ” &&
  “ ((-100) <= x1) ” &&
  “ (x1 <= 100) ” &&
  “ ((-100) <= y1) ” &&
  “ (y1 <= 100) ” &&
  “ ((-100) <= x2) ” &&
  “ (x2 <= 100) ” &&
  “ ((-100) <= y2) ” &&
  “ (y2 <= 100) ” &&
  “ (Pre x1 y1 x2 y2) ”
  &&  (((out + (3 * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_missing_i out 3 ((1 + 1) + 1) 4)
  ** (((out + (2 * sizeof(INT)))) # Int |-> (x2))
  ** (((out + (1 * sizeof(INT)))) # Int |-> ((y1 + retval)))
  ** (((out + ((0 : Int) * sizeof(INT)))) # Int |-> (x1))

noncomputable def solver_partial_solve_wit_11 : Prop :=
  forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (out : Int) ,
forall (PreH1 : (y1 ≠ y2)) (PreH2 : (x1 ≠ x2)) (PreH3 : ((-100) <= x1)) (PreH4 : (x1 <= 100)) (PreH5 : ((-100) <= y1)) (PreH6 : (y1 <= 100)) (PreH7 : ((-100) <= x2)) (PreH8 : (x2 <= 100)) (PreH9 : ((-100) <= y2)) (PreH10 : (y2 <= 100)) (PreH11 : (Pre x1 y1 x2 y2)) ,
  (intArray.undef_full out 4)
|--
  “ ((-200) <= (x1 - x2)) ” &&
  “ ((x1 - x2) <= 200) ” &&
  “ (y1 ≠ y2) ” &&
  “ (x1 ≠ x2) ” &&
  “ ((-100) <= x1) ” &&
  “ (x1 <= 100) ” &&
  “ ((-100) <= y1) ” &&
  “ (y1 <= 100) ” &&
  “ ((-100) <= x2) ” &&
  “ (x2 <= 100) ” &&
  “ ((-100) <= y2) ” &&
  “ (y2 <= 100) ” &&
  “ (Pre x1 y1 x2 y2) ”
  &&  (intArray.undef_full out 4)

noncomputable def solver_partial_solve_wit_12 : Prop :=
  forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (out : Int) (retval : Int) ,
forall (PreH1 : (retval = (Z.abs ((x1 - x2))))) (PreH2 : (y1 ≠ y2)) (PreH3 : (x1 ≠ x2)) (PreH4 : ((-100) <= x1)) (PreH5 : (x1 <= 100)) (PreH6 : ((-100) <= y1)) (PreH7 : (y1 <= 100)) (PreH8 : ((-100) <= x2)) (PreH9 : (x2 <= 100)) (PreH10 : ((-100) <= y2)) (PreH11 : (y2 <= 100)) (PreH12 : (Pre x1 y1 x2 y2)) ,
  (intArray.undef_full out 4)
|--
  “ ((-200) <= (y1 - y2)) ” &&
  “ ((y1 - y2) <= 200) ” &&
  “ (retval = (Z.abs ((x1 - x2)))) ” &&
  “ (y1 ≠ y2) ” &&
  “ (x1 ≠ x2) ” &&
  “ ((-100) <= x1) ” &&
  “ (x1 <= 100) ” &&
  “ ((-100) <= y1) ” &&
  “ (y1 <= 100) ” &&
  “ ((-100) <= x2) ” &&
  “ (x2 <= 100) ” &&
  “ ((-100) <= y2) ” &&
  “ (y2 <= 100) ” &&
  “ (Pre x1 y1 x2 y2) ”
  &&  (intArray.undef_full out 4)

noncomputable def solver_partial_solve_wit_13 : Prop :=
  forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (out : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval = retval_2)) (PreH2 : (retval_2 = (Z.abs ((y1 - y2))))) (PreH3 : (retval = (Z.abs ((x1 - x2))))) (PreH4 : (y1 ≠ y2)) (PreH5 : (x1 ≠ x2)) (PreH6 : ((-100) <= x1)) (PreH7 : (x1 <= 100)) (PreH8 : ((-100) <= y1)) (PreH9 : (y1 <= 100)) (PreH10 : ((-100) <= x2)) (PreH11 : (x2 <= 100)) (PreH12 : ((-100) <= y2)) (PreH13 : (y2 <= 100)) (PreH14 : (Pre x1 y1 x2 y2)) ,
  (intArray.undef_full out 4)
|--
  “ (retval = retval_2) ” &&
  “ (retval_2 = (Z.abs ((y1 - y2)))) ” &&
  “ (retval = (Z.abs ((x1 - x2)))) ” &&
  “ (y1 ≠ y2) ” &&
  “ (x1 ≠ x2) ” &&
  “ ((-100) <= x1) ” &&
  “ (x1 <= 100) ” &&
  “ ((-100) <= y1) ” &&
  “ (y1 <= 100) ” &&
  “ ((-100) <= x2) ” &&
  “ (x2 <= 100) ” &&
  “ ((-100) <= y2) ” &&
  “ (y2 <= 100) ” &&
  “ (Pre x1 y1 x2 y2) ”
  &&  (((out + ((0 : Int) * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg out 1 4)

noncomputable def solver_partial_solve_wit_14 : Prop :=
  forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (out : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval = retval_2)) (PreH2 : (retval_2 = (Z.abs ((y1 - y2))))) (PreH3 : (retval = (Z.abs ((x1 - x2))))) (PreH4 : (y1 ≠ y2)) (PreH5 : (x1 ≠ x2)) (PreH6 : ((-100) <= x1)) (PreH7 : (x1 <= 100)) (PreH8 : ((-100) <= y1)) (PreH9 : (y1 <= 100)) (PreH10 : ((-100) <= x2)) (PreH11 : (x2 <= 100)) (PreH12 : ((-100) <= y2)) (PreH13 : (y2 <= 100)) (PreH14 : (Pre x1 y1 x2 y2)) ,
  (((out + ((0 : Int) * sizeof(INT)))) # Int |-> (x1))
  ** (intArray.undef_seg out 1 4)
|--
  “ (retval = retval_2) ” &&
  “ (retval_2 = (Z.abs ((y1 - y2)))) ” &&
  “ (retval = (Z.abs ((x1 - x2)))) ” &&
  “ (y1 ≠ y2) ” &&
  “ (x1 ≠ x2) ” &&
  “ ((-100) <= x1) ” &&
  “ (x1 <= 100) ” &&
  “ ((-100) <= y1) ” &&
  “ (y1 <= 100) ” &&
  “ ((-100) <= x2) ” &&
  “ (x2 <= 100) ” &&
  “ ((-100) <= y2) ” &&
  “ (y2 <= 100) ” &&
  “ (Pre x1 y1 x2 y2) ”
  &&  (((out + (1 * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg out (1 + 1) 4)
  ** (((out + ((0 : Int) * sizeof(INT)))) # Int |-> (x1))

noncomputable def solver_partial_solve_wit_15 : Prop :=
  forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (out : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval = retval_2)) (PreH2 : (retval_2 = (Z.abs ((y1 - y2))))) (PreH3 : (retval = (Z.abs ((x1 - x2))))) (PreH4 : (y1 ≠ y2)) (PreH5 : (x1 ≠ x2)) (PreH6 : ((-100) <= x1)) (PreH7 : (x1 <= 100)) (PreH8 : ((-100) <= y1)) (PreH9 : (y1 <= 100)) (PreH10 : ((-100) <= x2)) (PreH11 : (x2 <= 100)) (PreH12 : ((-100) <= y2)) (PreH13 : (y2 <= 100)) (PreH14 : (Pre x1 y1 x2 y2)) ,
  (((out + (1 * sizeof(INT)))) # Int |-> (y2))
  ** (intArray.undef_seg out (1 + 1) 4)
  ** (((out + ((0 : Int) * sizeof(INT)))) # Int |-> (x1))
|--
  “ (retval = retval_2) ” &&
  “ (retval_2 = (Z.abs ((y1 - y2)))) ” &&
  “ (retval = (Z.abs ((x1 - x2)))) ” &&
  “ (y1 ≠ y2) ” &&
  “ (x1 ≠ x2) ” &&
  “ ((-100) <= x1) ” &&
  “ (x1 <= 100) ” &&
  “ ((-100) <= y1) ” &&
  “ (y1 <= 100) ” &&
  “ ((-100) <= x2) ” &&
  “ (x2 <= 100) ” &&
  “ ((-100) <= y2) ” &&
  “ (y2 <= 100) ” &&
  “ (Pre x1 y1 x2 y2) ”
  &&  (((out + (2 * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_missing_i out 2 (1 + 1) 4)
  ** (((out + (1 * sizeof(INT)))) # Int |-> (y2))
  ** (((out + ((0 : Int) * sizeof(INT)))) # Int |-> (x1))

noncomputable def solver_partial_solve_wit_16 : Prop :=
  forall (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (out : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval = retval_2)) (PreH2 : (retval_2 = (Z.abs ((y1 - y2))))) (PreH3 : (retval = (Z.abs ((x1 - x2))))) (PreH4 : (y1 ≠ y2)) (PreH5 : (x1 ≠ x2)) (PreH6 : ((-100) <= x1)) (PreH7 : (x1 <= 100)) (PreH8 : ((-100) <= y1)) (PreH9 : (y1 <= 100)) (PreH10 : ((-100) <= x2)) (PreH11 : (x2 <= 100)) (PreH12 : ((-100) <= y2)) (PreH13 : (y2 <= 100)) (PreH14 : (Pre x1 y1 x2 y2)) ,
  (intArray.undef_seg out ((1 + 1) + 1) 4)
  ** (((out + (2 * sizeof(INT)))) # Int |-> (x2))
  ** (((out + (1 * sizeof(INT)))) # Int |-> (y2))
  ** (((out + ((0 : Int) * sizeof(INT)))) # Int |-> (x1))
|--
  “ (retval = retval_2) ” &&
  “ (retval_2 = (Z.abs ((y1 - y2)))) ” &&
  “ (retval = (Z.abs ((x1 - x2)))) ” &&
  “ (y1 ≠ y2) ” &&
  “ (x1 ≠ x2) ” &&
  “ ((-100) <= x1) ” &&
  “ (x1 <= 100) ” &&
  “ ((-100) <= y1) ” &&
  “ (y1 <= 100) ” &&
  “ ((-100) <= x2) ” &&
  “ (x2 <= 100) ” &&
  “ ((-100) <= y2) ” &&
  “ (y2 <= 100) ” &&
  “ (Pre x1 y1 x2 y2) ”
  &&  (((out + (3 * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_missing_i out 3 ((1 + 1) + 1) 4)
  ** (((out + (2 * sizeof(INT)))) # Int |-> (x2))
  ** (((out + (1 * sizeof(INT)))) # Int |-> (y2))
  ** (((out + ((0 : Int) * sizeof(INT)))) # Int |-> (x1))


structure VC_Correct : Type where
  proof_of_iabs_safety_wit_1 : iabs_safety_wit_1
  proof_of_iabs_safety_wit_2 : iabs_safety_wit_2
  proof_of_solver_safety_wit_1 : solver_safety_wit_1
  proof_of_solver_safety_wit_2 : solver_safety_wit_2
  proof_of_solver_safety_wit_4 : solver_safety_wit_4
  proof_of_solver_safety_wit_5 : solver_safety_wit_5
  proof_of_solver_safety_wit_6 : solver_safety_wit_6
  proof_of_solver_safety_wit_7 : solver_safety_wit_7
  proof_of_solver_safety_wit_8 : solver_safety_wit_8
  proof_of_solver_safety_wit_9 : solver_safety_wit_9
  proof_of_solver_safety_wit_10 : solver_safety_wit_10
  proof_of_solver_safety_wit_11 : solver_safety_wit_11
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
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2
  proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3
  proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4
  proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5
  proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6
  proof_of_solver_partial_solve_wit_7 : solver_partial_solve_wit_7
  proof_of_solver_partial_solve_wit_8 : solver_partial_solve_wit_8
  proof_of_solver_partial_solve_wit_9 : solver_partial_solve_wit_9
  proof_of_solver_partial_solve_wit_10 : solver_partial_solve_wit_10
  proof_of_solver_partial_solve_wit_11 : solver_partial_solve_wit_11
  proof_of_solver_partial_solve_wit_12 : solver_partial_solve_wit_12
  proof_of_solver_partial_solve_wit_13 : solver_partial_solve_wit_13
  proof_of_solver_partial_solve_wit_14 : solver_partial_solve_wit_14
  proof_of_solver_partial_solve_wit_15 : solver_partial_solve_wit_15
  proof_of_solver_partial_solve_wit_16 : solver_partial_solve_wit_16
  proof_of_iabs_return_wit_1 : iabs_return_wit_1
  proof_of_iabs_return_wit_2 : iabs_return_wit_2
  proof_of_solver_safety_wit_3 : solver_safety_wit_3
  proof_of_solver_safety_wit_12 : solver_safety_wit_12
  proof_of_solver_return_wit_1 : solver_return_wit_1
  proof_of_solver_return_wit_2 : solver_return_wit_2
  proof_of_solver_return_wit_3 : solver_return_wit_3
  proof_of_solver_return_wit_4 : solver_return_wit_4

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P027_459A_pashmak_and_garden_goal
