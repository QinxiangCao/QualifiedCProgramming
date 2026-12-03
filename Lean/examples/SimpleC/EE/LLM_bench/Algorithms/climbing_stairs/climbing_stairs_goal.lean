import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.LLM_bench.Algorithms.climbing_stairs.climbing_stairs_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.climbing_stairs.climbing_stairs_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes
open SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.climbing_stairs.climbing_stairs_lib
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

noncomputable def climbStairs_safety_wit_1 : Prop :=
  forall (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 45)) ,
  ((( &( "prev" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def climbStairs_safety_wit_2 : Prop :=
  forall (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 45)) ,
  ((( &( "curr" ) )) # Int |->_)
  ** ((( &( "prev" ) )) # Int |-> (1))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def climbStairs_safety_wit_3 : Prop :=
  forall (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 45)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "curr" ) )) # Int |-> (1))
  ** ((( &( "prev" ) )) # Int |-> (1))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def climbStairs_safety_wit_4 : Prop :=
  (
forall (n : Int) (i : Int) (prev : Int) (curr : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 45)) (PreH4 : (2 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : ((0 : Int) <= prev)) (PreH7 : ((0 : Int) <= curr)) (PreH8 : (ClimbingStairsCount (i - 2) prev)) (PreH9 : (ClimbingStairsCount (i - 1) curr)) ,
  ((( &( "next" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "curr" ) )) # Int |-> (curr))
|--
  “ ((prev + curr) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (prev + curr)) ”
) ∨
(
forall (n : Int) (i : Int) (prev : Int) (curr : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 45)) (PreH4 : (2 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : ((0 : Int) <= prev)) (PreH7 : ((0 : Int) <= curr)) (PreH8 : (ClimbingStairsCount (i - 2) prev)) (PreH9 : (ClimbingStairsCount (i - 1) curr)) ,
  ((( &( "next" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "curr" ) )) # Int |-> (curr))
|--
  “ ((prev + curr) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (prev + curr)) ”
)

noncomputable def climbStairs_safety_wit_4_split_goal_1 : Prop :=
  forall (n : Int) (i : Int) (prev : Int) (curr : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 45)) (PreH4 : (2 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : ((0 : Int) <= prev)) (PreH7 : ((0 : Int) <= curr)) (PreH8 : (ClimbingStairsCount (i - 2) prev)) (PreH9 : (ClimbingStairsCount (i - 1) curr)) ,
  ((( &( "next" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "curr" ) )) # Int |-> (curr))
|--
  “ ((prev + curr) <= INT_MAX) ”

noncomputable def climbStairs_safety_wit_4_split_goal_2 : Prop :=
  forall (n : Int) (i : Int) (prev : Int) (curr : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 45)) (PreH4 : (2 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : ((0 : Int) <= prev)) (PreH7 : ((0 : Int) <= curr)) (PreH8 : (ClimbingStairsCount (i - 2) prev)) (PreH9 : (ClimbingStairsCount (i - 1) curr)) ,
  ((( &( "next" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "curr" ) )) # Int |-> (curr))
|--
  “ ((INT_MIN) <= (prev + curr)) ”

noncomputable def climbStairs_safety_wit_5 : Prop :=
  forall (n : Int) (i : Int) (prev : Int) (curr : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 45)) (PreH4 : (2 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : ((0 : Int) <= prev)) (PreH7 : ((0 : Int) <= curr)) (PreH8 : (ClimbingStairsCount (i - 2) prev)) (PreH9 : (ClimbingStairsCount (i - 1) curr)) ,
  ((( &( "next" ) )) # Int |-> ((prev + curr)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "prev" ) )) # Int |-> (curr))
  ** ((( &( "curr" ) )) # Int |-> ((prev + curr)))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def climbStairs_safety_wit_6 : Prop :=
  forall (n : Int) (i : Int) (prev : Int) (curr : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 45)) (PreH4 : (2 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : ((0 : Int) <= prev)) (PreH7 : ((0 : Int) <= curr)) (PreH8 : (ClimbingStairsCount (i - 2) prev)) (PreH9 : (ClimbingStairsCount (i - 1) curr)) ,
  ((( &( "next" ) )) # Int |-> ((prev + curr)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "prev" ) )) # Int |-> (curr))
  ** ((( &( "curr" ) )) # Int |-> ((prev + curr)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def climbStairs_entail_wit_1 : Prop :=
  (
forall (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 45)) ,
  TT && emp 
|--
  “ (1 <= n) ” &&
  “ (n <= 45) ” &&
  “ (2 <= 2) ” &&
  “ (2 <= (n + 1)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (ClimbingStairsCount (2 - 2) 1) ” &&
  “ (ClimbingStairsCount (2 - 1) 1) ”
  &&  emp
) ∨
(
forall (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 45)) ,
  TT && emp 
|--
  “ (ClimbingStairsCount (2 - 1) 1) ” &&
  “ (ClimbingStairsCount (2 - 2) 1) ”
  &&  emp
)

noncomputable def climbStairs_entail_wit_1_split_goal_1 : Prop :=
  forall (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 45)) ,
  (ClimbingStairsCount (2 - 1) 1)

noncomputable def climbStairs_entail_wit_1_split_goal_2 : Prop :=
  forall (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 45)) ,
  (ClimbingStairsCount (2 - 2) 1)

noncomputable def climbStairs_entail_wit_2 : Prop :=
  (
forall (n : Int) (i : Int) (prev : Int) (curr : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 45)) (PreH4 : (2 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : ((0 : Int) <= prev)) (PreH7 : ((0 : Int) <= curr)) (PreH8 : (ClimbingStairsCount (i - 2) prev)) (PreH9 : (ClimbingStairsCount (i - 1) curr)) ,
  TT && emp 
|--
  “ (1 <= n) ” &&
  “ (n <= 45) ” &&
  “ (2 <= (i + 1)) ” &&
  “ ((i + 1) <= (n + 1)) ” &&
  “ ((0 : Int) <= curr) ” &&
  “ ((0 : Int) <= (prev + curr)) ” &&
  “ (ClimbingStairsCount ((i + 1) - 2) curr) ” &&
  “ (ClimbingStairsCount ((i + 1) - 1) (prev + curr)) ”
  &&  emp
) ∨
(
forall (n : Int) (i : Int) (prev : Int) (curr : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 45)) (PreH4 : (2 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : ((0 : Int) <= prev)) (PreH7 : ((0 : Int) <= curr)) (PreH8 : (ClimbingStairsCount (i - 2) prev)) (PreH9 : (ClimbingStairsCount (i - 1) curr)) ,
  TT && emp 
|--
  “ (ClimbingStairsCount ((i + 1) - 1) (prev + curr)) ” &&
  “ (ClimbingStairsCount ((i + 1) - 2) curr) ”
  &&  emp
)

noncomputable def climbStairs_entail_wit_2_split_goal_1 : Prop :=
  forall (n : Int) (i : Int) (prev : Int) (curr : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 45)) (PreH4 : (2 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : ((0 : Int) <= prev)) (PreH7 : ((0 : Int) <= curr)) (PreH8 : (ClimbingStairsCount (i - 2) prev)) (PreH9 : (ClimbingStairsCount (i - 1) curr)) ,
  (ClimbingStairsCount ((i + 1) - 1) (prev + curr))

noncomputable def climbStairs_entail_wit_2_split_goal_2 : Prop :=
  forall (n : Int) (i : Int) (prev : Int) (curr : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 45)) (PreH4 : (2 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : ((0 : Int) <= prev)) (PreH7 : ((0 : Int) <= curr)) (PreH8 : (ClimbingStairsCount (i - 2) prev)) (PreH9 : (ClimbingStairsCount (i - 1) curr)) ,
  (ClimbingStairsCount ((i + 1) - 2) curr)

noncomputable def climbStairs_return_wit_1 : Prop :=
  (
forall (n : Int) (i : Int) (prev : Int) (curr : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 45)) (PreH4 : (2 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : ((0 : Int) <= prev)) (PreH7 : ((0 : Int) <= curr)) (PreH8 : (ClimbingStairsCount (i - 2) prev)) (PreH9 : (ClimbingStairsCount (i - 1) curr)) ,
  TT && emp 
|--
  “ (ClimbingStairsCount n curr) ”
  &&  emp
) ∨
(
forall (n : Int) (i : Int) (prev : Int) (curr : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 45)) (PreH4 : (2 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : ((0 : Int) <= prev)) (PreH7 : ((0 : Int) <= curr)) (PreH8 : (ClimbingStairsCount (i - 2) prev)) (PreH9 : (ClimbingStairsCount (i - 1) curr)) ,
  TT && emp 
|--
  “ (ClimbingStairsCount n curr) ”
  &&  emp
)

noncomputable def climbStairs_return_wit_1_split_goal_1 : Prop :=
  forall (n : Int) (i : Int) (prev : Int) (curr : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 45)) (PreH4 : (2 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : ((0 : Int) <= prev)) (PreH7 : ((0 : Int) <= curr)) (PreH8 : (ClimbingStairsCount (i - 2) prev)) (PreH9 : (ClimbingStairsCount (i - 1) curr)) ,
  (ClimbingStairsCount n curr)


structure VC_Correct : Type where
  proof_of_climbStairs_safety_wit_1 : climbStairs_safety_wit_1
  proof_of_climbStairs_safety_wit_2 : climbStairs_safety_wit_2
  proof_of_climbStairs_safety_wit_3 : climbStairs_safety_wit_3
  proof_of_climbStairs_safety_wit_5 : climbStairs_safety_wit_5
  proof_of_climbStairs_safety_wit_6 : climbStairs_safety_wit_6
  proof_of_climbStairs_safety_wit_4 : climbStairs_safety_wit_4
  proof_of_climbStairs_entail_wit_1 : climbStairs_entail_wit_1
  proof_of_climbStairs_entail_wit_2 : climbStairs_entail_wit_2
  proof_of_climbStairs_return_wit_1 : climbStairs_return_wit_1

end SimpleC.EE.LLM_bench.Algorithms.climbing_stairs.climbing_stairs_goal
