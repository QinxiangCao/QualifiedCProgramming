import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.LLM_bench.Algorithms.house_robber.house_robber_lib


set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.house_robber.house_robber_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes
open SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.house_robber.house_robber_lib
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

noncomputable def rob_safety_wit_1 : Prop :=
  forall (l : (List Int)) (nums : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (l)) = n)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "prev2" ) )) # Int |->_)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full nums n l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def rob_safety_wit_2 : Prop :=
  forall (l : (List Int)) (nums : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (l)) = n)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "prev1" ) )) # Int |->_)
  ** ((( &( "prev2" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full nums n l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def rob_safety_wit_3 : Prop :=
  forall (l : (List Int)) (nums : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (l)) = n)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "prev1" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "prev2" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full nums n l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def rob_safety_wit_4 : Prop :=
  (
forall (l : (List Int)) (nums : Int) (n : Int) (i : Int) (prev1 : Int) (prev2 : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (l)) = n)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (HouseRobberDPState l i prev2 prev1)) ,
  (intArray.full nums n l)
  ** ((( &( "take" ) )) # Int |->_)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "prev1" ) )) # Int |-> (prev1))
  ** ((( &( "prev2" ) )) # Int |-> (prev2))
|--
  “ ((prev2 + (Znth i l (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (prev2 + (Znth i l (0 : Int)))) ”
) ∨
(
forall (l : (List Int)) (nums : Int) (n : Int) (i : Int) (prev1 : Int) (prev2 : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (l)) = n)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (HouseRobberDPState l i prev2 prev1)) ,
  (intArray.full nums n l)
  ** ((( &( "take" ) )) # Int |->_)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "prev1" ) )) # Int |-> (prev1))
  ** ((( &( "prev2" ) )) # Int |-> (prev2))
|--
  “ ((prev2 + (Znth i l (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (prev2 + (Znth i l (0 : Int)))) ”
)

noncomputable def rob_safety_wit_4_split_goal_1 : Prop :=
  forall (l : (List Int)) (nums : Int) (n : Int) (i : Int) (prev1 : Int) (prev2 : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (l)) = n)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (HouseRobberDPState l i prev2 prev1)) ,
  (intArray.full nums n l)
  ** ((( &( "take" ) )) # Int |->_)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "prev1" ) )) # Int |-> (prev1))
  ** ((( &( "prev2" ) )) # Int |-> (prev2))
|--
  “ ((prev2 + (Znth i l (0 : Int))) <= INT_MAX) ”

noncomputable def rob_safety_wit_4_split_goal_2 : Prop :=
  forall (l : (List Int)) (nums : Int) (n : Int) (i : Int) (prev1 : Int) (prev2 : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (l)) = n)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (HouseRobberDPState l i prev2 prev1)) ,
  (intArray.full nums n l)
  ** ((( &( "take" ) )) # Int |->_)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "prev1" ) )) # Int |-> (prev1))
  ** ((( &( "prev2" ) )) # Int |-> (prev2))
|--
  “ ((INT_MIN) <= (prev2 + (Znth i l (0 : Int)))) ”

noncomputable def rob_safety_wit_5 : Prop :=
  forall (l : (List Int)) (nums : Int) (n : Int) (i : Int) (prev1 : Int) (prev2 : Int) ,
forall (PreH1 : ((prev2 + (Znth i l (0 : Int))) > prev1)) (PreH2 : (i < n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (HouseRobberDPState l i prev2 prev1)) ,
  (intArray.full nums n l)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "prev1" ) )) # Int |-> ((prev2 + (Znth i l (0 : Int)))))
  ** ((( &( "prev2" ) )) # Int |-> (prev1))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def rob_safety_wit_6 : Prop :=
  forall (l : (List Int)) (nums : Int) (n : Int) (i : Int) (prev1 : Int) (prev2 : Int) ,
forall (PreH1 : ((prev2 + (Znth i l (0 : Int))) > prev1)) (PreH2 : (i < n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (HouseRobberDPState l i prev2 prev1)) ,
  (intArray.full nums n l)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "prev1" ) )) # Int |-> ((prev2 + (Znth i l (0 : Int)))))
  ** ((( &( "prev2" ) )) # Int |-> (prev1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def rob_safety_wit_7 : Prop :=
  forall (l : (List Int)) (nums : Int) (n : Int) (i : Int) (prev1 : Int) (prev2 : Int) ,
forall (PreH1 : ((prev2 + (Znth i l (0 : Int))) <= prev1)) (PreH2 : (i < n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (HouseRobberDPState l i prev2 prev1)) ,
  (intArray.full nums n l)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "prev1" ) )) # Int |-> (prev1))
  ** ((( &( "prev2" ) )) # Int |-> (prev1))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def rob_safety_wit_8 : Prop :=
  forall (l : (List Int)) (nums : Int) (n : Int) (i : Int) (prev1 : Int) (prev2 : Int) ,
forall (PreH1 : ((prev2 + (Znth i l (0 : Int))) <= prev1)) (PreH2 : (i < n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (HouseRobberDPState l i prev2 prev1)) ,
  (intArray.full nums n l)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "prev1" ) )) # Int |-> (prev1))
  ** ((( &( "prev2" ) )) # Int |-> (prev1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def rob_entail_wit_1 : Prop :=
  (
forall (l : (List Int)) (nums : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (l)) = n)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full nums n l)
|--
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (HouseRobberDPState l (0 : Int) (0 : Int) (0 : Int)) ”
  &&  (intArray.full nums n l)
) ∨
(
forall (l : (List Int)) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (l)) = n)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  TT && emp 
|--
  “ (HouseRobberDPState l (0 : Int) (0 : Int) (0 : Int)) ”
  &&  emp
)

noncomputable def rob_entail_wit_1_split_goal_1 : Prop :=
  forall (l : (List Int)) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (l)) = n)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (HouseRobberDPState l (0 : Int) (0 : Int) (0 : Int))

noncomputable def rob_entail_wit_2_1 : Prop :=
  (
forall (l : (List Int)) (nums : Int) (n : Int) (i : Int) (prev1 : Int) (prev2 : Int) ,
forall (PreH1 : ((prev2 + (Znth i l (0 : Int))) > prev1)) (PreH2 : (i < n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (HouseRobberDPState l i prev2 prev1)) ,
  (intArray.full nums n l)
|--
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (HouseRobberDPState l (i + 1) prev1 (prev2 + (Znth i l (0 : Int)))) ”
  &&  (intArray.full nums n l)
) ∨
(
forall (l : (List Int)) (n : Int) (i : Int) (prev1 : Int) (prev2 : Int) ,
forall (PreH1 : ((prev2 + (Znth i l (0 : Int))) > prev1)) (PreH2 : (i < n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (HouseRobberDPState l i prev2 prev1)) ,
  TT && emp 
|--
  “ (HouseRobberDPState l (i + 1) prev1 (prev2 + (Znth i l (0 : Int)))) ”
  &&  emp
)

noncomputable def rob_entail_wit_2_1_split_goal_1 : Prop :=
  forall (l : (List Int)) (n : Int) (i : Int) (prev1 : Int) (prev2 : Int) ,
forall (PreH1 : ((prev2 + (Znth i l (0 : Int))) > prev1)) (PreH2 : (i < n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (HouseRobberDPState l i prev2 prev1)) ,
  (HouseRobberDPState l (i + 1) prev1 (prev2 + (Znth i l (0 : Int))))

noncomputable def rob_entail_wit_2_2 : Prop :=
  (
forall (l : (List Int)) (nums : Int) (n : Int) (i : Int) (prev1 : Int) (prev2 : Int) ,
forall (PreH1 : ((prev2 + (Znth i l (0 : Int))) <= prev1)) (PreH2 : (i < n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (HouseRobberDPState l i prev2 prev1)) ,
  (intArray.full nums n l)
|--
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (HouseRobberDPState l (i + 1) prev1 prev1) ”
  &&  (intArray.full nums n l)
) ∨
(
forall (l : (List Int)) (n : Int) (i : Int) (prev1 : Int) (prev2 : Int) ,
forall (PreH1 : ((prev2 + (Znth i l (0 : Int))) <= prev1)) (PreH2 : (i < n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (HouseRobberDPState l i prev2 prev1)) ,
  TT && emp 
|--
  “ (HouseRobberDPState l (i + 1) prev1 prev1) ”
  &&  emp
)

noncomputable def rob_entail_wit_2_2_split_goal_1 : Prop :=
  forall (l : (List Int)) (n : Int) (i : Int) (prev1 : Int) (prev2 : Int) ,
forall (PreH1 : ((prev2 + (Znth i l (0 : Int))) <= prev1)) (PreH2 : (i < n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (HouseRobberDPState l i prev2 prev1)) ,
  (HouseRobberDPState l (i + 1) prev1 prev1)

noncomputable def rob_return_wit_1 : Prop :=
  (
forall (l : (List Int)) (nums : Int) (n : Int) (i : Int) (prev1 : Int) (prev2 : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (l)) = n)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (HouseRobberDPState l i prev2 prev1)) ,
  (intArray.full nums n l)
|--
  “ (HouseRobberAnswer l prev1) ”
  &&  (intArray.full nums n l)
) ∨
(
forall (l : (List Int)) (n : Int) (i : Int) (prev1 : Int) (prev2 : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (l)) = n)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (HouseRobberDPState l i prev2 prev1)) ,
  TT && emp 
|--
  “ (HouseRobberAnswer l prev1) ”
  &&  emp
)

noncomputable def rob_return_wit_1_split_goal_1 : Prop :=
  forall (l : (List Int)) (n : Int) (i : Int) (prev1 : Int) (prev2 : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (l)) = n)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (HouseRobberDPState l i prev2 prev1)) ,
  (HouseRobberAnswer l prev1)

noncomputable def rob_partial_solve_wit_1 : Prop :=
  forall (l : (List Int)) (nums : Int) (n : Int) (i : Int) (prev1 : Int) (prev2 : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (l)) = n)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (HouseRobberDPState l i prev2 prev1)) ,
  (intArray.full nums n l)
|--
  “ (i < n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (HouseRobberDPState l i prev2 prev1) ”
  &&  (((nums + (i * sizeof(INT)))) # Int |-> ((Znth i l (0 : Int))))
  ** (intArray.missing_i nums i (0 : Int) n l)


structure VC_Correct : Type where
  proof_of_rob_safety_wit_1 : rob_safety_wit_1
  proof_of_rob_safety_wit_2 : rob_safety_wit_2
  proof_of_rob_safety_wit_3 : rob_safety_wit_3
  proof_of_rob_safety_wit_5 : rob_safety_wit_5
  proof_of_rob_safety_wit_6 : rob_safety_wit_6
  proof_of_rob_safety_wit_7 : rob_safety_wit_7
  proof_of_rob_safety_wit_8 : rob_safety_wit_8
  proof_of_rob_partial_solve_wit_1 : rob_partial_solve_wit_1
  proof_of_rob_safety_wit_4 : rob_safety_wit_4
  proof_of_rob_entail_wit_1 : rob_entail_wit_1
  proof_of_rob_entail_wit_2_1 : rob_entail_wit_2_1
  proof_of_rob_entail_wit_2_2 : rob_entail_wit_2_2
  proof_of_rob_return_wit_1 : rob_return_wit_1

end SimpleC.EE.LLM_bench.Algorithms.house_robber.house_robber_goal
