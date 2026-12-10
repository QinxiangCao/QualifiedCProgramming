import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P033_1737B_elas_fitness_and_the_luxury_number_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P033_1737B_elas_fitness_and_the_luxury_number_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes
open SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P033_1737B_elas_fitness_and_the_luxury_number_lib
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

noncomputable def isqrt_safety_wit_1 : Prop :=
  forall (v : Int) ,
forall (PreH1 : ((0 : Int) <= v)) (PreH2 : (v <= 1000000000000000000)) ,
  ((( &( "hi" ) )) # Int64 |->_)
  ** ((( &( "lo" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "v" ) )) # Int64 |-> (v))
|--
  “ (2000000000 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 2000000000) ”

noncomputable def isqrt_safety_wit_2 : Prop :=
  forall (v : Int) ,
forall (PreH1 : ((0 : Int) <= v)) (PreH2 : (v <= 1000000000000000000)) ,
  ((( &( "lo" ) )) # Int64 |->_)
  ** ((( &( "v" ) )) # Int64 |-> (v))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def isqrt_safety_wit_3 : Prop :=
  (
forall (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v <= 1000000000000000000)) (PreH4 : ((0 : Int) <= lo)) (PreH5 : (lo <= hi)) (PreH6 : (hi <= 2000000000)) (PreH7 : (SqrtSearchBounds v lo hi)) ,
  ((( &( "mid" ) )) # Int64 |->_)
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
|--
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ”
) ∨
(
forall (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v <= 1000000000000000000)) (PreH4 : ((0 : Int) <= lo)) (PreH5 : (lo <= hi)) (PreH6 : (hi <= 2000000000)) (PreH7 : (SqrtSearchBounds v lo hi)) ,
  ((( &( "mid" ) )) # Int64 |->_)
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
|--
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ”
)

noncomputable def isqrt_safety_wit_3_split_goal_1 : Prop :=
  forall (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v <= 1000000000000000000)) (PreH4 : ((0 : Int) <= lo)) (PreH5 : (lo <= hi)) (PreH6 : (hi <= 2000000000)) (PreH7 : (SqrtSearchBounds v lo hi)) ,
  ((( &( "mid" ) )) # Int64 |->_)
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
|--
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= 9223372036854775807) ”

noncomputable def isqrt_safety_wit_3_split_goal_2 : Prop :=
  forall (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v <= 1000000000000000000)) (PreH4 : ((0 : Int) <= lo)) (PreH5 : (lo <= hi)) (PreH6 : (hi <= 2000000000)) (PreH7 : (SqrtSearchBounds v lo hi)) ,
  ((( &( "mid" ) )) # Int64 |->_)
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
|--
  “ ((-9223372036854775808) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ”

noncomputable def isqrt_safety_wit_4 : Prop :=
  forall (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v <= 1000000000000000000)) (PreH4 : ((0 : Int) <= lo)) (PreH5 : (lo <= hi)) (PreH6 : (hi <= 2000000000)) (PreH7 : (SqrtSearchBounds v lo hi)) ,
  ((( &( "mid" ) )) # Int64 |->_)
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
|--
  “ ((((hi - lo) + 1) ≠ (-9223372036854775808)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def isqrt_safety_wit_5 : Prop :=
  forall (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v <= 1000000000000000000)) (PreH4 : ((0 : Int) <= lo)) (PreH5 : (lo <= hi)) (PreH6 : (hi <= 2000000000)) (PreH7 : (SqrtSearchBounds v lo hi)) ,
  ((( &( "mid" ) )) # Int64 |->_)
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
|--
  “ (((hi - lo) + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((hi - lo) + 1)) ”

noncomputable def isqrt_safety_wit_6 : Prop :=
  forall (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v <= 1000000000000000000)) (PreH4 : ((0 : Int) <= lo)) (PreH5 : (lo <= hi)) (PreH6 : (hi <= 2000000000)) (PreH7 : (SqrtSearchBounds v lo hi)) ,
  ((( &( "mid" ) )) # Int64 |->_)
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
|--
  “ ((hi - lo) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (hi - lo)) ”

noncomputable def isqrt_safety_wit_7 : Prop :=
  forall (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v <= 1000000000000000000)) (PreH4 : ((0 : Int) <= lo)) (PreH5 : (lo <= hi)) (PreH6 : (hi <= 2000000000)) (PreH7 : (SqrtSearchBounds v lo hi)) ,
  ((( &( "mid" ) )) # Int64 |->_)
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def isqrt_safety_wit_8 : Prop :=
  forall (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v <= 1000000000000000000)) (PreH4 : ((0 : Int) <= lo)) (PreH5 : (lo <= hi)) (PreH6 : (hi <= 2000000000)) (PreH7 : (SqrtSearchBounds v lo hi)) ,
  ((( &( "mid" ) )) # Int64 |->_)
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def isqrt_safety_wit_9 : Prop :=
  (
forall (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v <= 1000000000000000000)) (PreH4 : ((0 : Int) <= lo)) (PreH5 : (lo <= hi)) (PreH6 : (hi <= 2000000000)) (PreH7 : (SqrtSearchBounds v lo hi)) ,
  ((( &( "mid" ) )) # Int64 |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
|--
  “ ((v ≠ (-9223372036854775808)) ∨ ((lo + (Z.quot ((hi - lo) + 1) 2)) ≠ (-1))) ” &&
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) ≠ (0 : Int)) ”
) ∨
(
forall (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v <= 1000000000000000000)) (PreH4 : ((0 : Int) <= lo)) (PreH5 : (lo <= hi)) (PreH6 : (hi <= 2000000000)) (PreH7 : (SqrtSearchBounds v lo hi)) ,
  ((( &( "mid" ) )) # Int64 |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
|--
  “ ((v ≠ (-9223372036854775808)) ∨ ((lo + (Z.quot ((hi - lo) + 1) 2)) ≠ (-1))) ” &&
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) ≠ (0 : Int)) ”
)

noncomputable def isqrt_safety_wit_9_split_goal_1 : Prop :=
  forall (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v <= 1000000000000000000)) (PreH4 : ((0 : Int) <= lo)) (PreH5 : (lo <= hi)) (PreH6 : (hi <= 2000000000)) (PreH7 : (SqrtSearchBounds v lo hi)) ,
  ((( &( "mid" ) )) # Int64 |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
|--
  “ ((v ≠ (-9223372036854775808)) ∨ ((lo + (Z.quot ((hi - lo) + 1) 2)) ≠ (-1))) ”

noncomputable def isqrt_safety_wit_9_split_goal_2 : Prop :=
  forall (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v <= 1000000000000000000)) (PreH4 : ((0 : Int) <= lo)) (PreH5 : (lo <= hi)) (PreH6 : (hi <= 2000000000)) (PreH7 : (SqrtSearchBounds v lo hi)) ,
  ((( &( "mid" ) )) # Int64 |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
|--
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) ≠ (0 : Int)) ”

noncomputable def isqrt_safety_wit_10 : Prop :=
  (
forall (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((lo + (Z.quot ((hi - lo) + 1) 2)) > (Z.quot v (lo + (Z.quot ((hi - lo) + 1) 2))))) (PreH2 : (lo < hi)) (PreH3 : ((0 : Int) <= v)) (PreH4 : (v <= 1000000000000000000)) (PreH5 : ((0 : Int) <= lo)) (PreH6 : (lo <= hi)) (PreH7 : (hi <= 2000000000)) (PreH8 : (SqrtSearchBounds v lo hi)) ,
  ((( &( "mid" ) )) # Int64 |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
|--
  “ (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1)) ”
) ∨
(
forall (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((lo + (Z.quot ((hi - lo) + 1) 2)) > (Z.quot v (lo + (Z.quot ((hi - lo) + 1) 2))))) (PreH2 : (lo < hi)) (PreH3 : ((0 : Int) <= v)) (PreH4 : (v <= 1000000000000000000)) (PreH5 : ((0 : Int) <= lo)) (PreH6 : (lo <= hi)) (PreH7 : (hi <= 2000000000)) (PreH8 : (SqrtSearchBounds v lo hi)) ,
  ((( &( "mid" ) )) # Int64 |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
|--
  “ (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1)) ”
)

noncomputable def isqrt_safety_wit_10_split_goal_1 : Prop :=
  forall (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((lo + (Z.quot ((hi - lo) + 1) 2)) > (Z.quot v (lo + (Z.quot ((hi - lo) + 1) 2))))) (PreH2 : (lo < hi)) (PreH3 : ((0 : Int) <= v)) (PreH4 : (v <= 1000000000000000000)) (PreH5 : ((0 : Int) <= lo)) (PreH6 : (lo <= hi)) (PreH7 : (hi <= 2000000000)) (PreH8 : (SqrtSearchBounds v lo hi)) ,
  ((( &( "mid" ) )) # Int64 |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
|--
  “ (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) <= 9223372036854775807) ”

noncomputable def isqrt_safety_wit_10_split_goal_2 : Prop :=
  forall (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((lo + (Z.quot ((hi - lo) + 1) 2)) > (Z.quot v (lo + (Z.quot ((hi - lo) + 1) 2))))) (PreH2 : (lo < hi)) (PreH3 : ((0 : Int) <= v)) (PreH4 : (v <= 1000000000000000000)) (PreH5 : ((0 : Int) <= lo)) (PreH6 : (lo <= hi)) (PreH7 : (hi <= 2000000000)) (PreH8 : (SqrtSearchBounds v lo hi)) ,
  ((( &( "mid" ) )) # Int64 |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
|--
  “ ((-9223372036854775808) <= ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1)) ”

noncomputable def isqrt_safety_wit_11 : Prop :=
  forall (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((lo + (Z.quot ((hi - lo) + 1) 2)) > (Z.quot v (lo + (Z.quot ((hi - lo) + 1) 2))))) (PreH2 : (lo < hi)) (PreH3 : ((0 : Int) <= v)) (PreH4 : (v <= 1000000000000000000)) (PreH5 : ((0 : Int) <= lo)) (PreH6 : (lo <= hi)) (PreH7 : (hi <= 2000000000)) (PreH8 : (SqrtSearchBounds v lo hi)) ,
  ((( &( "mid" ) )) # Int64 |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "v" ) )) # Int64 |-> (v))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def isqrt_entail_wit_1 : Prop :=
  (
forall (v : Int) ,
forall (PreH1 : ((0 : Int) <= v)) (PreH2 : (v <= 1000000000000000000)) ,
  TT && emp 
|--
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000000000000000000) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 2000000000) ” &&
  “ (2000000000 <= 2000000000) ” &&
  “ (SqrtSearchBounds v (0 : Int) 2000000000) ”
  &&  emp
) ∨
(
forall (v : Int) ,
forall (PreH1 : ((0 : Int) <= v)) (PreH2 : (v <= 1000000000000000000)) ,
  TT && emp 
|--
  “ (SqrtSearchBounds v (0 : Int) 2000000000) ”
  &&  emp
)

noncomputable def isqrt_entail_wit_1_split_goal_1 : Prop :=
  forall (v : Int) ,
forall (PreH1 : ((0 : Int) <= v)) (PreH2 : (v <= 1000000000000000000)) ,
  (SqrtSearchBounds v (0 : Int) 2000000000)

noncomputable def isqrt_entail_wit_2_1 : Prop :=
  (
forall (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((lo + (Z.quot ((hi - lo) + 1) 2)) <= (Z.quot v (lo + (Z.quot ((hi - lo) + 1) 2))))) (PreH2 : (lo < hi)) (PreH3 : ((0 : Int) <= v)) (PreH4 : (v <= 1000000000000000000)) (PreH5 : ((0 : Int) <= lo)) (PreH6 : (lo <= hi)) (PreH7 : (hi <= 2000000000)) (PreH8 : (SqrtSearchBounds v lo hi)) ,
  TT && emp 
|--
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000000000000000000) ” &&
  “ ((0 : Int) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ” &&
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= hi) ” &&
  “ (hi <= 2000000000) ” &&
  “ (SqrtSearchBounds v (lo + (Z.quot ((hi - lo) + 1) 2)) hi) ”
  &&  emp
) ∨
(
forall (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((lo + (Z.quot ((hi - lo) + 1) 2)) <= (Z.quot v (lo + (Z.quot ((hi - lo) + 1) 2))))) (PreH2 : (lo < hi)) (PreH3 : ((0 : Int) <= v)) (PreH4 : (v <= 1000000000000000000)) (PreH5 : ((0 : Int) <= lo)) (PreH6 : (lo <= hi)) (PreH7 : (hi <= 2000000000)) (PreH8 : (SqrtSearchBounds v lo hi)) ,
  TT && emp 
|--
  “ (SqrtSearchBounds v (lo + (Z.quot ((hi - lo) + 1) 2)) hi) ” &&
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= hi) ” &&
  “ ((0 : Int) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ”
  &&  emp
)

noncomputable def isqrt_entail_wit_2_1_split_goal_1 : Prop :=
  forall (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((lo + (Z.quot ((hi - lo) + 1) 2)) <= (Z.quot v (lo + (Z.quot ((hi - lo) + 1) 2))))) (PreH2 : (lo < hi)) (PreH3 : ((0 : Int) <= v)) (PreH4 : (v <= 1000000000000000000)) (PreH5 : ((0 : Int) <= lo)) (PreH6 : (lo <= hi)) (PreH7 : (hi <= 2000000000)) (PreH8 : (SqrtSearchBounds v lo hi)) ,
  (SqrtSearchBounds v (lo + (Z.quot ((hi - lo) + 1) 2)) hi)

noncomputable def isqrt_entail_wit_2_1_split_goal_2 : Prop :=
  forall (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((lo + (Z.quot ((hi - lo) + 1) 2)) <= (Z.quot v (lo + (Z.quot ((hi - lo) + 1) 2))))) (PreH2 : (lo < hi)) (PreH3 : ((0 : Int) <= v)) (PreH4 : (v <= 1000000000000000000)) (PreH5 : ((0 : Int) <= lo)) (PreH6 : (lo <= hi)) (PreH7 : (hi <= 2000000000)) (PreH8 : (SqrtSearchBounds v lo hi)) ,
  ((lo + (Z.quot ((hi - lo) + 1) 2)) <= hi)

noncomputable def isqrt_entail_wit_2_1_split_goal_3 : Prop :=
  forall (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((lo + (Z.quot ((hi - lo) + 1) 2)) <= (Z.quot v (lo + (Z.quot ((hi - lo) + 1) 2))))) (PreH2 : (lo < hi)) (PreH3 : ((0 : Int) <= v)) (PreH4 : (v <= 1000000000000000000)) (PreH5 : ((0 : Int) <= lo)) (PreH6 : (lo <= hi)) (PreH7 : (hi <= 2000000000)) (PreH8 : (SqrtSearchBounds v lo hi)) ,
  ((0 : Int) <= (lo + (Z.quot ((hi - lo) + 1) 2)))

noncomputable def isqrt_entail_wit_2_2 : Prop :=
  (
forall (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((lo + (Z.quot ((hi - lo) + 1) 2)) > (Z.quot v (lo + (Z.quot ((hi - lo) + 1) 2))))) (PreH2 : (lo < hi)) (PreH3 : ((0 : Int) <= v)) (PreH4 : (v <= 1000000000000000000)) (PreH5 : ((0 : Int) <= lo)) (PreH6 : (lo <= hi)) (PreH7 : (hi <= 2000000000)) (PreH8 : (SqrtSearchBounds v lo hi)) ,
  TT && emp 
|--
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000000000000000000) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1)) ” &&
  “ (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) <= 2000000000) ” &&
  “ (SqrtSearchBounds v lo ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1)) ”
  &&  emp
) ∨
(
forall (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((lo + (Z.quot ((hi - lo) + 1) 2)) > (Z.quot v (lo + (Z.quot ((hi - lo) + 1) 2))))) (PreH2 : (lo < hi)) (PreH3 : ((0 : Int) <= v)) (PreH4 : (v <= 1000000000000000000)) (PreH5 : ((0 : Int) <= lo)) (PreH6 : (lo <= hi)) (PreH7 : (hi <= 2000000000)) (PreH8 : (SqrtSearchBounds v lo hi)) ,
  TT && emp 
|--
  “ (SqrtSearchBounds v lo ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1)) ” &&
  “ (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) <= 2000000000) ” &&
  “ (lo <= ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1)) ”
  &&  emp
)

noncomputable def isqrt_entail_wit_2_2_split_goal_1 : Prop :=
  forall (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((lo + (Z.quot ((hi - lo) + 1) 2)) > (Z.quot v (lo + (Z.quot ((hi - lo) + 1) 2))))) (PreH2 : (lo < hi)) (PreH3 : ((0 : Int) <= v)) (PreH4 : (v <= 1000000000000000000)) (PreH5 : ((0 : Int) <= lo)) (PreH6 : (lo <= hi)) (PreH7 : (hi <= 2000000000)) (PreH8 : (SqrtSearchBounds v lo hi)) ,
  (SqrtSearchBounds v lo ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1))

noncomputable def isqrt_entail_wit_2_2_split_goal_2 : Prop :=
  forall (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((lo + (Z.quot ((hi - lo) + 1) 2)) > (Z.quot v (lo + (Z.quot ((hi - lo) + 1) 2))))) (PreH2 : (lo < hi)) (PreH3 : ((0 : Int) <= v)) (PreH4 : (v <= 1000000000000000000)) (PreH5 : ((0 : Int) <= lo)) (PreH6 : (lo <= hi)) (PreH7 : (hi <= 2000000000)) (PreH8 : (SqrtSearchBounds v lo hi)) ,
  (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) <= 2000000000)

noncomputable def isqrt_entail_wit_2_2_split_goal_3 : Prop :=
  forall (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((lo + (Z.quot ((hi - lo) + 1) 2)) > (Z.quot v (lo + (Z.quot ((hi - lo) + 1) 2))))) (PreH2 : (lo < hi)) (PreH3 : ((0 : Int) <= v)) (PreH4 : (v <= 1000000000000000000)) (PreH5 : ((0 : Int) <= lo)) (PreH6 : (lo <= hi)) (PreH7 : (hi <= 2000000000)) (PreH8 : (SqrtSearchBounds v lo hi)) ,
  (lo <= ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1))

noncomputable def isqrt_return_wit_1 : Prop :=
  (
forall (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo >= hi)) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v <= 1000000000000000000)) (PreH4 : ((0 : Int) <= lo)) (PreH5 : (lo <= hi)) (PreH6 : (hi <= 2000000000)) (PreH7 : (SqrtSearchBounds v lo hi)) ,
  TT && emp 
|--
  “ (ISqrtSpec v lo) ”
  &&  emp
) ∨
(
forall (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo >= hi)) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v <= 1000000000000000000)) (PreH4 : ((0 : Int) <= lo)) (PreH5 : (lo <= hi)) (PreH6 : (hi <= 2000000000)) (PreH7 : (SqrtSearchBounds v lo hi)) ,
  TT && emp 
|--
  “ (ISqrtSpec v lo) ”
  &&  emp
)

noncomputable def isqrt_return_wit_1_split_goal_1 : Prop :=
  forall (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo >= hi)) (PreH2 : ((0 : Int) <= v)) (PreH3 : (v <= 1000000000000000000)) (PreH4 : ((0 : Int) <= lo)) (PreH5 : (lo <= hi)) (PreH6 : (hi <= 2000000000)) (PreH7 : (SqrtSearchBounds v lo hi)) ,
  (ISqrtSpec v lo)

noncomputable def count_upto_safety_wit_1 : Prop :=
  forall (x : Int) ,
forall (PreH1 : ((0 : Int) <= x)) (PreH2 : (x <= 1000000000000000000)) ,
  ((( &( "x" ) )) # Int64 |-> (x))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def count_upto_safety_wit_2 : Prop :=
  forall (x : Int) ,
forall (PreH1 : (x <= (0 : Int))) (PreH2 : ((0 : Int) <= x)) (PreH3 : (x <= 1000000000000000000)) ,
  ((( &( "x" ) )) # Int64 |-> (x))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def count_upto_safety_wit_3 : Prop :=
  (
forall (x : Int) (retval : Int) ,
forall (PreH1 : (ISqrtSpec x retval)) (PreH2 : (x > (0 : Int))) (PreH3 : ((0 : Int) <= x)) (PreH4 : (x <= 1000000000000000000)) ,
  ((( &( "cnt" ) )) # Int64 |->_)
  ** ((( &( "s" ) )) # Int64 |-> (retval))
  ** ((( &( "x" ) )) # Int64 |-> (x))
|--
  “ ((3 * (retval - 1)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (3 * (retval - 1))) ”
) ∨
(
forall (x : Int) (retval : Int) ,
forall (PreH1 : (ISqrtSpec x retval)) (PreH2 : (x > (0 : Int))) (PreH3 : ((0 : Int) <= x)) (PreH4 : (x <= 1000000000000000000)) ,
  ((( &( "cnt" ) )) # Int64 |->_)
  ** ((( &( "s" ) )) # Int64 |-> (retval))
  ** ((( &( "x" ) )) # Int64 |-> (x))
|--
  “ ((3 * (retval - 1)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (3 * (retval - 1))) ”
)

noncomputable def count_upto_safety_wit_3_split_goal_1 : Prop :=
  forall (x : Int) (retval : Int) ,
forall (PreH1 : (ISqrtSpec x retval)) (PreH2 : (x > (0 : Int))) (PreH3 : ((0 : Int) <= x)) (PreH4 : (x <= 1000000000000000000)) ,
  ((( &( "cnt" ) )) # Int64 |->_)
  ** ((( &( "s" ) )) # Int64 |-> (retval))
  ** ((( &( "x" ) )) # Int64 |-> (x))
|--
  “ ((3 * (retval - 1)) <= 9223372036854775807) ”

noncomputable def count_upto_safety_wit_3_split_goal_2 : Prop :=
  forall (x : Int) (retval : Int) ,
forall (PreH1 : (ISqrtSpec x retval)) (PreH2 : (x > (0 : Int))) (PreH3 : ((0 : Int) <= x)) (PreH4 : (x <= 1000000000000000000)) ,
  ((( &( "cnt" ) )) # Int64 |->_)
  ** ((( &( "s" ) )) # Int64 |-> (retval))
  ** ((( &( "x" ) )) # Int64 |-> (x))
|--
  “ ((-9223372036854775808) <= (3 * (retval - 1))) ”

noncomputable def count_upto_safety_wit_4 : Prop :=
  (
forall (x : Int) (retval : Int) ,
forall (PreH1 : (ISqrtSpec x retval)) (PreH2 : (x > (0 : Int))) (PreH3 : ((0 : Int) <= x)) (PreH4 : (x <= 1000000000000000000)) ,
  ((( &( "cnt" ) )) # Int64 |->_)
  ** ((( &( "s" ) )) # Int64 |-> (retval))
  ** ((( &( "x" ) )) # Int64 |-> (x))
|--
  “ ((retval - 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (retval - 1)) ”
) ∨
(
forall (x : Int) (retval : Int) ,
forall (PreH1 : (ISqrtSpec x retval)) (PreH2 : (x > (0 : Int))) (PreH3 : ((0 : Int) <= x)) (PreH4 : (x <= 1000000000000000000)) ,
  ((( &( "cnt" ) )) # Int64 |->_)
  ** ((( &( "s" ) )) # Int64 |-> (retval))
  ** ((( &( "x" ) )) # Int64 |-> (x))
|--
  “ ((retval - 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (retval - 1)) ”
)

noncomputable def count_upto_safety_wit_4_split_goal_1 : Prop :=
  forall (x : Int) (retval : Int) ,
forall (PreH1 : (ISqrtSpec x retval)) (PreH2 : (x > (0 : Int))) (PreH3 : ((0 : Int) <= x)) (PreH4 : (x <= 1000000000000000000)) ,
  ((( &( "cnt" ) )) # Int64 |->_)
  ** ((( &( "s" ) )) # Int64 |-> (retval))
  ** ((( &( "x" ) )) # Int64 |-> (x))
|--
  “ ((retval - 1) <= 9223372036854775807) ”

noncomputable def count_upto_safety_wit_4_split_goal_2 : Prop :=
  forall (x : Int) (retval : Int) ,
forall (PreH1 : (ISqrtSpec x retval)) (PreH2 : (x > (0 : Int))) (PreH3 : ((0 : Int) <= x)) (PreH4 : (x <= 1000000000000000000)) ,
  ((( &( "cnt" ) )) # Int64 |->_)
  ** ((( &( "s" ) )) # Int64 |-> (retval))
  ** ((( &( "x" ) )) # Int64 |-> (x))
|--
  “ ((-9223372036854775808) <= (retval - 1)) ”

noncomputable def count_upto_safety_wit_5 : Prop :=
  forall (x : Int) (retval : Int) ,
forall (PreH1 : (ISqrtSpec x retval)) (PreH2 : (x > (0 : Int))) (PreH3 : ((0 : Int) <= x)) (PreH4 : (x <= 1000000000000000000)) ,
  ((( &( "cnt" ) )) # Int64 |->_)
  ** ((( &( "s" ) )) # Int64 |-> (retval))
  ** ((( &( "x" ) )) # Int64 |-> (x))
|--
  “ (3 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 3) ”

noncomputable def count_upto_safety_wit_6 : Prop :=
  forall (x : Int) (retval : Int) ,
forall (PreH1 : (ISqrtSpec x retval)) (PreH2 : (x > (0 : Int))) (PreH3 : ((0 : Int) <= x)) (PreH4 : (x <= 1000000000000000000)) ,
  ((( &( "cnt" ) )) # Int64 |->_)
  ** ((( &( "s" ) )) # Int64 |-> (retval))
  ** ((( &( "x" ) )) # Int64 |-> (x))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def count_upto_safety_wit_7 : Prop :=
  (
forall (x : Int) (retval : Int) ,
forall (PreH1 : (ISqrtSpec x retval)) (PreH2 : (x > (0 : Int))) (PreH3 : ((0 : Int) <= x)) (PreH4 : (x <= 1000000000000000000)) ,
  ((( &( "base" ) )) # Int64 |->_)
  ** ((( &( "cnt" ) )) # Int64 |-> ((3 * (retval - 1))))
  ** ((( &( "s" ) )) # Int64 |-> (retval))
  ** ((( &( "x" ) )) # Int64 |-> (x))
|--
  “ ((retval * retval) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (retval * retval)) ”
) ∨
(
forall (x : Int) (retval : Int) ,
forall (PreH1 : (ISqrtSpec x retval)) (PreH2 : (x > (0 : Int))) (PreH3 : ((0 : Int) <= x)) (PreH4 : (x <= 1000000000000000000)) ,
  ((( &( "base" ) )) # Int64 |->_)
  ** ((( &( "cnt" ) )) # Int64 |-> ((3 * (retval - 1))))
  ** ((( &( "s" ) )) # Int64 |-> (retval))
  ** ((( &( "x" ) )) # Int64 |-> (x))
|--
  “ ((retval * retval) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (retval * retval)) ”
)

noncomputable def count_upto_safety_wit_7_split_goal_1 : Prop :=
  forall (x : Int) (retval : Int) ,
forall (PreH1 : (ISqrtSpec x retval)) (PreH2 : (x > (0 : Int))) (PreH3 : ((0 : Int) <= x)) (PreH4 : (x <= 1000000000000000000)) ,
  ((( &( "base" ) )) # Int64 |->_)
  ** ((( &( "cnt" ) )) # Int64 |-> ((3 * (retval - 1))))
  ** ((( &( "s" ) )) # Int64 |-> (retval))
  ** ((( &( "x" ) )) # Int64 |-> (x))
|--
  “ ((retval * retval) <= 9223372036854775807) ”

noncomputable def count_upto_safety_wit_7_split_goal_2 : Prop :=
  forall (x : Int) (retval : Int) ,
forall (PreH1 : (ISqrtSpec x retval)) (PreH2 : (x > (0 : Int))) (PreH3 : ((0 : Int) <= x)) (PreH4 : (x <= 1000000000000000000)) ,
  ((( &( "base" ) )) # Int64 |->_)
  ** ((( &( "cnt" ) )) # Int64 |-> ((3 * (retval - 1))))
  ** ((( &( "s" ) )) # Int64 |-> (retval))
  ** ((( &( "x" ) )) # Int64 |-> (x))
|--
  “ ((-9223372036854775808) <= (retval * retval)) ”

noncomputable def count_upto_safety_wit_8 : Prop :=
  forall (x : Int) (retval : Int) ,
forall (PreH1 : (ISqrtSpec x retval)) (PreH2 : (x > (0 : Int))) (PreH3 : ((0 : Int) <= x)) (PreH4 : (x <= 1000000000000000000)) ,
  ((( &( "m" ) )) # Int |->_)
  ** ((( &( "base" ) )) # Int64 |-> ((retval * retval)))
  ** ((( &( "cnt" ) )) # Int64 |-> ((3 * (retval - 1))))
  ** ((( &( "s" ) )) # Int64 |-> (retval))
  ** ((( &( "x" ) )) # Int64 |-> (x))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def count_upto_safety_wit_9 : Prop :=
  forall (x : Int) (s : Int) (base : Int) (m : Int) (cnt : Int) ,
forall (PreH1 : (1 <= x)) (PreH2 : (x <= 1000000000000000000)) (PreH3 : (1 <= s)) (PreH4 : (s <= 1000000000)) (PreH5 : (ISqrtSpec x s)) (PreH6 : (base = (s * s))) (PreH7 : ((0 : Int) <= m)) (PreH8 : (m <= 3)) (PreH9 : ((0 : Int) <= cnt)) (PreH10 : (cnt <= (3 * s))) (PreH11 : (cnt <= 3000000000)) (PreH12 : (LuxuryBlockPrefix x s m cnt)) ,
  ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "s" ) )) # Int64 |-> (s))
  ** ((( &( "base" ) )) # Int64 |-> (base))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "cnt" ) )) # Int64 |-> (cnt))
|--
  “ (3 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 3) ”

noncomputable def count_upto_safety_wit_10 : Prop :=
  forall (x : Int) (s : Int) (base : Int) (m : Int) (cnt : Int) ,
forall (PreH1 : (m < 3)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (1 <= s)) (PreH5 : (s <= 1000000000)) (PreH6 : (ISqrtSpec x s)) (PreH7 : (base = (s * s))) (PreH8 : ((0 : Int) <= m)) (PreH9 : (m <= 3)) (PreH10 : ((0 : Int) <= cnt)) (PreH11 : (cnt <= (3 * s))) (PreH12 : (cnt <= 3000000000)) (PreH13 : (LuxuryBlockPrefix x s m cnt)) ,
  ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "s" ) )) # Int64 |-> (s))
  ** ((( &( "base" ) )) # Int64 |-> (base))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "cnt" ) )) # Int64 |-> (cnt))
|--
  “ ((base + (m * s)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (base + (m * s))) ”

noncomputable def count_upto_safety_wit_11 : Prop :=
  forall (x : Int) (s : Int) (base : Int) (m : Int) (cnt : Int) ,
forall (PreH1 : (m < 3)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (1 <= s)) (PreH5 : (s <= 1000000000)) (PreH6 : (ISqrtSpec x s)) (PreH7 : (base = (s * s))) (PreH8 : ((0 : Int) <= m)) (PreH9 : (m <= 3)) (PreH10 : ((0 : Int) <= cnt)) (PreH11 : (cnt <= (3 * s))) (PreH12 : (cnt <= 3000000000)) (PreH13 : (LuxuryBlockPrefix x s m cnt)) ,
  ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "s" ) )) # Int64 |-> (s))
  ** ((( &( "base" ) )) # Int64 |-> (base))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "cnt" ) )) # Int64 |-> (cnt))
|--
  “ ((m * s) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (m * s)) ”

noncomputable def count_upto_safety_wit_12 : Prop :=
  forall (x : Int) (s : Int) (base : Int) (m : Int) (cnt : Int) ,
forall (PreH1 : ((base + (m * s)) <= x)) (PreH2 : (m < 3)) (PreH3 : (1 <= x)) (PreH4 : (x <= 1000000000000000000)) (PreH5 : (1 <= s)) (PreH6 : (s <= 1000000000)) (PreH7 : (ISqrtSpec x s)) (PreH8 : (base = (s * s))) (PreH9 : ((0 : Int) <= m)) (PreH10 : (m <= 3)) (PreH11 : ((0 : Int) <= cnt)) (PreH12 : (cnt <= (3 * s))) (PreH13 : (cnt <= 3000000000)) (PreH14 : (LuxuryBlockPrefix x s m cnt)) ,
  ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "s" ) )) # Int64 |-> (s))
  ** ((( &( "base" ) )) # Int64 |-> (base))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "cnt" ) )) # Int64 |-> (cnt))
|--
  “ ((cnt + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (cnt + 1)) ”

noncomputable def count_upto_safety_wit_13 : Prop :=
  forall (x : Int) (s : Int) (base : Int) (m : Int) (cnt : Int) ,
forall (PreH1 : ((base + (m * s)) <= x)) (PreH2 : (m < 3)) (PreH3 : (1 <= x)) (PreH4 : (x <= 1000000000000000000)) (PreH5 : (1 <= s)) (PreH6 : (s <= 1000000000)) (PreH7 : (ISqrtSpec x s)) (PreH8 : (base = (s * s))) (PreH9 : ((0 : Int) <= m)) (PreH10 : (m <= 3)) (PreH11 : ((0 : Int) <= cnt)) (PreH12 : (cnt <= (3 * s))) (PreH13 : (cnt <= 3000000000)) (PreH14 : (LuxuryBlockPrefix x s m cnt)) ,
  ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "s" ) )) # Int64 |-> (s))
  ** ((( &( "base" ) )) # Int64 |-> (base))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "cnt" ) )) # Int64 |-> (cnt))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def count_upto_safety_wit_14 : Prop :=
  forall (x : Int) (s : Int) (base : Int) (m : Int) (cnt : Int) ,
forall (PreH1 : ((base + (m * s)) <= x)) (PreH2 : (m < 3)) (PreH3 : (1 <= x)) (PreH4 : (x <= 1000000000000000000)) (PreH5 : (1 <= s)) (PreH6 : (s <= 1000000000)) (PreH7 : (ISqrtSpec x s)) (PreH8 : (base = (s * s))) (PreH9 : ((0 : Int) <= m)) (PreH10 : (m <= 3)) (PreH11 : ((0 : Int) <= cnt)) (PreH12 : (cnt <= (3 * s))) (PreH13 : (cnt <= 3000000000)) (PreH14 : (LuxuryBlockPrefix x s m cnt)) ,
  ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "s" ) )) # Int64 |-> (s))
  ** ((( &( "base" ) )) # Int64 |-> (base))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "cnt" ) )) # Int64 |-> ((cnt + 1)))
|--
  “ ((m + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (m + 1)) ”

noncomputable def count_upto_safety_wit_15 : Prop :=
  forall (x : Int) (s : Int) (base : Int) (m : Int) (cnt : Int) ,
forall (PreH1 : ((base + (m * s)) <= x)) (PreH2 : (m < 3)) (PreH3 : (1 <= x)) (PreH4 : (x <= 1000000000000000000)) (PreH5 : (1 <= s)) (PreH6 : (s <= 1000000000)) (PreH7 : (ISqrtSpec x s)) (PreH8 : (base = (s * s))) (PreH9 : ((0 : Int) <= m)) (PreH10 : (m <= 3)) (PreH11 : ((0 : Int) <= cnt)) (PreH12 : (cnt <= (3 * s))) (PreH13 : (cnt <= 3000000000)) (PreH14 : (LuxuryBlockPrefix x s m cnt)) ,
  ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "s" ) )) # Int64 |-> (s))
  ** ((( &( "base" ) )) # Int64 |-> (base))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "cnt" ) )) # Int64 |-> ((cnt + 1)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def count_upto_safety_wit_16 : Prop :=
  forall (x : Int) (s : Int) (base : Int) (m : Int) (cnt : Int) ,
forall (PreH1 : ((base + (m * s)) > x)) (PreH2 : (m < 3)) (PreH3 : (1 <= x)) (PreH4 : (x <= 1000000000000000000)) (PreH5 : (1 <= s)) (PreH6 : (s <= 1000000000)) (PreH7 : (ISqrtSpec x s)) (PreH8 : (base = (s * s))) (PreH9 : ((0 : Int) <= m)) (PreH10 : (m <= 3)) (PreH11 : ((0 : Int) <= cnt)) (PreH12 : (cnt <= (3 * s))) (PreH13 : (cnt <= 3000000000)) (PreH14 : (LuxuryBlockPrefix x s m cnt)) ,
  ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "s" ) )) # Int64 |-> (s))
  ** ((( &( "base" ) )) # Int64 |-> (base))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "cnt" ) )) # Int64 |-> (cnt))
|--
  “ ((m + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (m + 1)) ”

noncomputable def count_upto_safety_wit_17 : Prop :=
  forall (x : Int) (s : Int) (base : Int) (m : Int) (cnt : Int) ,
forall (PreH1 : ((base + (m * s)) > x)) (PreH2 : (m < 3)) (PreH3 : (1 <= x)) (PreH4 : (x <= 1000000000000000000)) (PreH5 : (1 <= s)) (PreH6 : (s <= 1000000000)) (PreH7 : (ISqrtSpec x s)) (PreH8 : (base = (s * s))) (PreH9 : ((0 : Int) <= m)) (PreH10 : (m <= 3)) (PreH11 : ((0 : Int) <= cnt)) (PreH12 : (cnt <= (3 * s))) (PreH13 : (cnt <= 3000000000)) (PreH14 : (LuxuryBlockPrefix x s m cnt)) ,
  ((( &( "x" ) )) # Int64 |-> (x))
  ** ((( &( "s" ) )) # Int64 |-> (s))
  ** ((( &( "base" ) )) # Int64 |-> (base))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "cnt" ) )) # Int64 |-> (cnt))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def count_upto_entail_wit_1 : Prop :=
  (
forall (x : Int) (retval : Int) ,
forall (PreH1 : (ISqrtSpec x retval)) (PreH2 : (x > (0 : Int))) (PreH3 : ((0 : Int) <= x)) (PreH4 : (x <= 1000000000000000000)) ,
  TT && emp 
|--
  “ (1 <= x) ” &&
  “ (x <= 1000000000000000000) ” &&
  “ (1 <= retval) ” &&
  “ (retval <= 1000000000) ” &&
  “ (ISqrtSpec x retval) ” &&
  “ ((retval * retval) = (retval * retval)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 3) ” &&
  “ ((0 : Int) <= (3 * (retval - 1))) ” &&
  “ ((3 * (retval - 1)) <= (3 * retval)) ” &&
  “ ((3 * (retval - 1)) <= 3000000000) ” &&
  “ (LuxuryBlockPrefix x retval (0 : Int) (3 * (retval - 1))) ”
  &&  emp
) ∨
(
forall (x : Int) (retval : Int) ,
forall (PreH1 : (ISqrtSpec x retval)) (PreH2 : (x > (0 : Int))) (PreH3 : ((0 : Int) <= x)) (PreH4 : (x <= 1000000000000000000)) ,
  TT && emp 
|--
  “ (LuxuryBlockPrefix x retval (0 : Int) (3 * (retval - 1))) ” &&
  “ ((3 * (retval - 1)) <= 3000000000) ” &&
  “ ((0 : Int) <= (3 * (retval - 1))) ” &&
  “ (retval <= 1000000000) ” &&
  “ (1 <= retval) ”
  &&  emp
)

noncomputable def count_upto_entail_wit_1_split_goal_1 : Prop :=
  forall (x : Int) (retval : Int) ,
forall (PreH1 : (ISqrtSpec x retval)) (PreH2 : (x > (0 : Int))) (PreH3 : ((0 : Int) <= x)) (PreH4 : (x <= 1000000000000000000)) ,
  (LuxuryBlockPrefix x retval (0 : Int) (3 * (retval - 1)))

noncomputable def count_upto_entail_wit_1_split_goal_2 : Prop :=
  forall (x : Int) (retval : Int) ,
forall (PreH1 : (ISqrtSpec x retval)) (PreH2 : (x > (0 : Int))) (PreH3 : ((0 : Int) <= x)) (PreH4 : (x <= 1000000000000000000)) ,
  ((3 * (retval - 1)) <= 3000000000)

noncomputable def count_upto_entail_wit_1_split_goal_3 : Prop :=
  forall (x : Int) (retval : Int) ,
forall (PreH1 : (ISqrtSpec x retval)) (PreH2 : (x > (0 : Int))) (PreH3 : ((0 : Int) <= x)) (PreH4 : (x <= 1000000000000000000)) ,
  ((0 : Int) <= (3 * (retval - 1)))

noncomputable def count_upto_entail_wit_1_split_goal_4 : Prop :=
  forall (x : Int) (retval : Int) ,
forall (PreH1 : (ISqrtSpec x retval)) (PreH2 : (x > (0 : Int))) (PreH3 : ((0 : Int) <= x)) (PreH4 : (x <= 1000000000000000000)) ,
  (retval <= 1000000000)

noncomputable def count_upto_entail_wit_1_split_goal_5 : Prop :=
  forall (x : Int) (retval : Int) ,
forall (PreH1 : (ISqrtSpec x retval)) (PreH2 : (x > (0 : Int))) (PreH3 : ((0 : Int) <= x)) (PreH4 : (x <= 1000000000000000000)) ,
  (1 <= retval)

noncomputable def count_upto_entail_wit_2_1 : Prop :=
  (
forall (x : Int) (s : Int) (base : Int) (m : Int) (cnt : Int) ,
forall (PreH1 : ((base + (m * s)) <= x)) (PreH2 : (m < 3)) (PreH3 : (1 <= x)) (PreH4 : (x <= 1000000000000000000)) (PreH5 : (1 <= s)) (PreH6 : (s <= 1000000000)) (PreH7 : (ISqrtSpec x s)) (PreH8 : (base = (s * s))) (PreH9 : ((0 : Int) <= m)) (PreH10 : (m <= 3)) (PreH11 : ((0 : Int) <= cnt)) (PreH12 : (cnt <= (3 * s))) (PreH13 : (cnt <= 3000000000)) (PreH14 : (LuxuryBlockPrefix x s m cnt)) ,
  TT && emp 
|--
  “ (1 <= x) ” &&
  “ (x <= 1000000000000000000) ” &&
  “ (1 <= s) ” &&
  “ (s <= 1000000000) ” &&
  “ (ISqrtSpec x s) ” &&
  “ (base = (s * s)) ” &&
  “ ((0 : Int) <= (m + 1)) ” &&
  “ ((m + 1) <= 3) ” &&
  “ ((0 : Int) <= (cnt + 1)) ” &&
  “ ((cnt + 1) <= (3 * s)) ” &&
  “ ((cnt + 1) <= 3000000000) ” &&
  “ (LuxuryBlockPrefix x s (m + 1) (cnt + 1)) ”
  &&  emp
) ∨
(
forall (x : Int) (s : Int) (base : Int) (m : Int) (cnt : Int) ,
forall (PreH1 : ((base + (m * s)) <= x)) (PreH2 : (m < 3)) (PreH3 : (1 <= x)) (PreH4 : (x <= 1000000000000000000)) (PreH5 : (1 <= s)) (PreH6 : (s <= 1000000000)) (PreH7 : (ISqrtSpec x s)) (PreH8 : (base = (s * s))) (PreH9 : ((0 : Int) <= m)) (PreH10 : (m <= 3)) (PreH11 : ((0 : Int) <= cnt)) (PreH12 : (cnt <= (3 * s))) (PreH13 : (cnt <= 3000000000)) (PreH14 : (LuxuryBlockPrefix x s m cnt)) ,
  TT && emp 
|--
  “ (LuxuryBlockPrefix x s (m + 1) (cnt + 1)) ” &&
  “ ((cnt + 1) <= 3000000000) ” &&
  “ ((cnt + 1) <= (3 * s)) ”
  &&  emp
)

noncomputable def count_upto_entail_wit_2_1_split_goal_1 : Prop :=
  forall (x : Int) (s : Int) (base : Int) (m : Int) (cnt : Int) ,
forall (PreH1 : ((base + (m * s)) <= x)) (PreH2 : (m < 3)) (PreH3 : (1 <= x)) (PreH4 : (x <= 1000000000000000000)) (PreH5 : (1 <= s)) (PreH6 : (s <= 1000000000)) (PreH7 : (ISqrtSpec x s)) (PreH8 : (base = (s * s))) (PreH9 : ((0 : Int) <= m)) (PreH10 : (m <= 3)) (PreH11 : ((0 : Int) <= cnt)) (PreH12 : (cnt <= (3 * s))) (PreH13 : (cnt <= 3000000000)) (PreH14 : (LuxuryBlockPrefix x s m cnt)) ,
  (LuxuryBlockPrefix x s (m + 1) (cnt + 1))

noncomputable def count_upto_entail_wit_2_1_split_goal_2 : Prop :=
  forall (x : Int) (s : Int) (base : Int) (m : Int) (cnt : Int) ,
forall (PreH1 : ((base + (m * s)) <= x)) (PreH2 : (m < 3)) (PreH3 : (1 <= x)) (PreH4 : (x <= 1000000000000000000)) (PreH5 : (1 <= s)) (PreH6 : (s <= 1000000000)) (PreH7 : (ISqrtSpec x s)) (PreH8 : (base = (s * s))) (PreH9 : ((0 : Int) <= m)) (PreH10 : (m <= 3)) (PreH11 : ((0 : Int) <= cnt)) (PreH12 : (cnt <= (3 * s))) (PreH13 : (cnt <= 3000000000)) (PreH14 : (LuxuryBlockPrefix x s m cnt)) ,
  ((cnt + 1) <= 3000000000)

noncomputable def count_upto_entail_wit_2_1_split_goal_3 : Prop :=
  forall (x : Int) (s : Int) (base : Int) (m : Int) (cnt : Int) ,
forall (PreH1 : ((base + (m * s)) <= x)) (PreH2 : (m < 3)) (PreH3 : (1 <= x)) (PreH4 : (x <= 1000000000000000000)) (PreH5 : (1 <= s)) (PreH6 : (s <= 1000000000)) (PreH7 : (ISqrtSpec x s)) (PreH8 : (base = (s * s))) (PreH9 : ((0 : Int) <= m)) (PreH10 : (m <= 3)) (PreH11 : ((0 : Int) <= cnt)) (PreH12 : (cnt <= (3 * s))) (PreH13 : (cnt <= 3000000000)) (PreH14 : (LuxuryBlockPrefix x s m cnt)) ,
  ((cnt + 1) <= (3 * s))

noncomputable def count_upto_entail_wit_2_2 : Prop :=
  (
forall (x : Int) (s : Int) (base : Int) (m : Int) (cnt : Int) ,
forall (PreH1 : ((base + (m * s)) > x)) (PreH2 : (m < 3)) (PreH3 : (1 <= x)) (PreH4 : (x <= 1000000000000000000)) (PreH5 : (1 <= s)) (PreH6 : (s <= 1000000000)) (PreH7 : (ISqrtSpec x s)) (PreH8 : (base = (s * s))) (PreH9 : ((0 : Int) <= m)) (PreH10 : (m <= 3)) (PreH11 : ((0 : Int) <= cnt)) (PreH12 : (cnt <= (3 * s))) (PreH13 : (cnt <= 3000000000)) (PreH14 : (LuxuryBlockPrefix x s m cnt)) ,
  TT && emp 
|--
  “ (1 <= x) ” &&
  “ (x <= 1000000000000000000) ” &&
  “ (1 <= s) ” &&
  “ (s <= 1000000000) ” &&
  “ (ISqrtSpec x s) ” &&
  “ (base = (s * s)) ” &&
  “ ((0 : Int) <= (m + 1)) ” &&
  “ ((m + 1) <= 3) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= (3 * s)) ” &&
  “ (cnt <= 3000000000) ” &&
  “ (LuxuryBlockPrefix x s (m + 1) cnt) ”
  &&  emp
) ∨
(
forall (x : Int) (s : Int) (base : Int) (m : Int) (cnt : Int) ,
forall (PreH1 : ((base + (m * s)) > x)) (PreH2 : (m < 3)) (PreH3 : (1 <= x)) (PreH4 : (x <= 1000000000000000000)) (PreH5 : (1 <= s)) (PreH6 : (s <= 1000000000)) (PreH7 : (ISqrtSpec x s)) (PreH8 : (base = (s * s))) (PreH9 : ((0 : Int) <= m)) (PreH10 : (m <= 3)) (PreH11 : ((0 : Int) <= cnt)) (PreH12 : (cnt <= (3 * s))) (PreH13 : (cnt <= 3000000000)) (PreH14 : (LuxuryBlockPrefix x s m cnt)) ,
  TT && emp 
|--
  “ (LuxuryBlockPrefix x s (m + 1) cnt) ”
  &&  emp
)

noncomputable def count_upto_entail_wit_2_2_split_goal_1 : Prop :=
  forall (x : Int) (s : Int) (base : Int) (m : Int) (cnt : Int) ,
forall (PreH1 : ((base + (m * s)) > x)) (PreH2 : (m < 3)) (PreH3 : (1 <= x)) (PreH4 : (x <= 1000000000000000000)) (PreH5 : (1 <= s)) (PreH6 : (s <= 1000000000)) (PreH7 : (ISqrtSpec x s)) (PreH8 : (base = (s * s))) (PreH9 : ((0 : Int) <= m)) (PreH10 : (m <= 3)) (PreH11 : ((0 : Int) <= cnt)) (PreH12 : (cnt <= (3 * s))) (PreH13 : (cnt <= 3000000000)) (PreH14 : (LuxuryBlockPrefix x s m cnt)) ,
  (LuxuryBlockPrefix x s (m + 1) cnt)

noncomputable def count_upto_return_wit_1 : Prop :=
  (
forall (x : Int) (s : Int) (base : Int) (m : Int) (cnt : Int) ,
forall (PreH1 : (m >= 3)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (1 <= s)) (PreH5 : (s <= 1000000000)) (PreH6 : (ISqrtSpec x s)) (PreH7 : (base = (s * s))) (PreH8 : ((0 : Int) <= m)) (PreH9 : (m <= 3)) (PreH10 : ((0 : Int) <= cnt)) (PreH11 : (cnt <= (3 * s))) (PreH12 : (cnt <= 3000000000)) (PreH13 : (LuxuryBlockPrefix x s m cnt)) ,
  TT && emp 
|--
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= 3000000000) ” &&
  “ (LuxuryCountUpto x cnt) ”
  &&  emp
) ∨
(
forall (x : Int) (s : Int) (base : Int) (m : Int) (cnt : Int) ,
forall (PreH1 : (m >= 3)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (1 <= s)) (PreH5 : (s <= 1000000000)) (PreH6 : (ISqrtSpec x s)) (PreH7 : (base = (s * s))) (PreH8 : ((0 : Int) <= m)) (PreH9 : (m <= 3)) (PreH10 : ((0 : Int) <= cnt)) (PreH11 : (cnt <= (3 * s))) (PreH12 : (cnt <= 3000000000)) (PreH13 : (LuxuryBlockPrefix x s m cnt)) ,
  TT && emp 
|--
  “ (LuxuryCountUpto x cnt) ”
  &&  emp
)

noncomputable def count_upto_return_wit_1_split_goal_1 : Prop :=
  forall (x : Int) (s : Int) (base : Int) (m : Int) (cnt : Int) ,
forall (PreH1 : (m >= 3)) (PreH2 : (1 <= x)) (PreH3 : (x <= 1000000000000000000)) (PreH4 : (1 <= s)) (PreH5 : (s <= 1000000000)) (PreH6 : (ISqrtSpec x s)) (PreH7 : (base = (s * s))) (PreH8 : ((0 : Int) <= m)) (PreH9 : (m <= 3)) (PreH10 : ((0 : Int) <= cnt)) (PreH11 : (cnt <= (3 * s))) (PreH12 : (cnt <= 3000000000)) (PreH13 : (LuxuryBlockPrefix x s m cnt)) ,
  (LuxuryCountUpto x cnt)

noncomputable def count_upto_return_wit_2 : Prop :=
  (
forall (x : Int) ,
forall (PreH1 : (x <= (0 : Int))) (PreH2 : ((0 : Int) <= x)) (PreH3 : (x <= 1000000000000000000)) ,
  TT && emp 
|--
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 3000000000) ” &&
  “ (LuxuryCountUpto x (0 : Int)) ”
  &&  emp
) ∨
(
forall (x : Int) ,
forall (PreH1 : (x <= (0 : Int))) (PreH2 : ((0 : Int) <= x)) (PreH3 : (x <= 1000000000000000000)) ,
  TT && emp 
|--
  “ (LuxuryCountUpto x (0 : Int)) ”
  &&  emp
)

noncomputable def count_upto_return_wit_2_split_goal_1 : Prop :=
  forall (x : Int) ,
forall (PreH1 : (x <= (0 : Int))) (PreH2 : ((0 : Int) <= x)) (PreH3 : (x <= 1000000000000000000)) ,
  (LuxuryCountUpto x (0 : Int))

noncomputable def count_upto_partial_solve_wit_1 : Prop :=
  forall (x : Int) ,
forall (PreH1 : (x > (0 : Int))) (PreH2 : ((0 : Int) <= x)) (PreH3 : (x <= 1000000000000000000)) ,
  TT && emp 
|--
  “ ((0 : Int) <= x) ” &&
  “ (x <= 1000000000000000000) ” &&
  “ (x > (0 : Int)) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x <= 1000000000000000000) ”
  &&  emp

noncomputable def solver_safety_wit_1 : Prop :=
  forall (l : Int) (r : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= retval_2)) (PreH2 : (retval_2 <= 3000000000)) (PreH3 : (LuxuryCountUpto (l - 1) retval_2)) (PreH4 : ((0 : Int) <= retval)) (PreH5 : (retval <= 3000000000)) (PreH6 : (LuxuryCountUpto r retval)) (PreH7 : (1 <= l)) (PreH8 : (l <= r)) (PreH9 : (r <= 1000000000000000000)) ,
  ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "r" ) )) # Int64 |-> (r))
|--
  “ ((retval - retval_2) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (retval - retval_2)) ”

noncomputable def solver_safety_wit_2 : Prop :=
  forall (l : Int) (r : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 3000000000)) (PreH3 : (LuxuryCountUpto r retval)) (PreH4 : (1 <= l)) (PreH5 : (l <= r)) (PreH6 : (r <= 1000000000000000000)) ,
  ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "r" ) )) # Int64 |-> (r))
|--
  “ ((l - 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (l - 1)) ”

noncomputable def solver_safety_wit_3 : Prop :=
  forall (l : Int) (r : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 3000000000)) (PreH3 : (LuxuryCountUpto r retval)) (PreH4 : (1 <= l)) (PreH5 : (l <= r)) (PreH6 : (r <= 1000000000000000000)) ,
  ((( &( "l" ) )) # Int64 |-> (l))
  ** ((( &( "r" ) )) # Int64 |-> (r))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_return_wit_1 : Prop :=
  (
forall (l : Int) (r : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= retval_2)) (PreH2 : (retval_2 <= 3000000000)) (PreH3 : (LuxuryCountUpto (l - 1) retval_2)) (PreH4 : ((0 : Int) <= retval)) (PreH5 : (retval <= 3000000000)) (PreH6 : (LuxuryCountUpto r retval)) (PreH7 : (1 <= l)) (PreH8 : (l <= r)) (PreH9 : (r <= 1000000000000000000)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P033_1737B_elas_fitness_and_the_luxury_number_lib.Spec  l r (retval - retval_2)) ”
  &&  emp
) ∨
(
forall (l : Int) (r : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= retval_2)) (PreH2 : (retval_2 <= 3000000000)) (PreH3 : (LuxuryCountUpto (l - 1) retval_2)) (PreH4 : ((0 : Int) <= retval)) (PreH5 : (retval <= 3000000000)) (PreH6 : (LuxuryCountUpto r retval)) (PreH7 : (1 <= l)) (PreH8 : (l <= r)) (PreH9 : (r <= 1000000000000000000)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P033_1737B_elas_fitness_and_the_luxury_number_lib.Spec  l r (retval - retval_2)) ”
  &&  emp
)

noncomputable def solver_return_wit_1_split_goal_1 : Prop :=
  forall (l : Int) (r : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= retval_2)) (PreH2 : (retval_2 <= 3000000000)) (PreH3 : (LuxuryCountUpto (l - 1) retval_2)) (PreH4 : ((0 : Int) <= retval)) (PreH5 : (retval <= 3000000000)) (PreH6 : (LuxuryCountUpto r retval)) (PreH7 : (1 <= l)) (PreH8 : (l <= r)) (PreH9 : (r <= 1000000000000000000)) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P033_1737B_elas_fitness_and_the_luxury_number_lib.Spec  l r (retval - retval_2))

noncomputable def solver_partial_solve_wit_1 : Prop :=
  forall (l : Int) (r : Int) ,
forall (PreH1 : (1 <= l)) (PreH2 : (l <= r)) (PreH3 : (r <= 1000000000000000000)) ,
  TT && emp 
|--
  “ ((0 : Int) <= r) ” &&
  “ (r <= 1000000000000000000) ” &&
  “ (1 <= l) ” &&
  “ (l <= r) ” &&
  “ (r <= 1000000000000000000) ”
  &&  emp

noncomputable def solver_partial_solve_wit_2 : Prop :=
  forall (l : Int) (r : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 3000000000)) (PreH3 : (LuxuryCountUpto r retval)) (PreH4 : (1 <= l)) (PreH5 : (l <= r)) (PreH6 : (r <= 1000000000000000000)) ,
  TT && emp 
|--
  “ ((0 : Int) <= (l - 1)) ” &&
  “ ((l - 1) <= 1000000000000000000) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval <= 3000000000) ” &&
  “ (LuxuryCountUpto r retval) ” &&
  “ (1 <= l) ” &&
  “ (l <= r) ” &&
  “ (r <= 1000000000000000000) ”
  &&  emp


structure VC_Correct : Type where
  proof_of_isqrt_safety_wit_1 : isqrt_safety_wit_1
  proof_of_isqrt_safety_wit_2 : isqrt_safety_wit_2
  proof_of_isqrt_safety_wit_4 : isqrt_safety_wit_4
  proof_of_isqrt_safety_wit_5 : isqrt_safety_wit_5
  proof_of_isqrt_safety_wit_6 : isqrt_safety_wit_6
  proof_of_isqrt_safety_wit_7 : isqrt_safety_wit_7
  proof_of_isqrt_safety_wit_8 : isqrt_safety_wit_8
  proof_of_isqrt_safety_wit_11 : isqrt_safety_wit_11
  proof_of_count_upto_safety_wit_1 : count_upto_safety_wit_1
  proof_of_count_upto_safety_wit_2 : count_upto_safety_wit_2
  proof_of_count_upto_safety_wit_5 : count_upto_safety_wit_5
  proof_of_count_upto_safety_wit_6 : count_upto_safety_wit_6
  proof_of_count_upto_safety_wit_8 : count_upto_safety_wit_8
  proof_of_count_upto_safety_wit_9 : count_upto_safety_wit_9
  proof_of_count_upto_safety_wit_10 : count_upto_safety_wit_10
  proof_of_count_upto_safety_wit_11 : count_upto_safety_wit_11
  proof_of_count_upto_safety_wit_12 : count_upto_safety_wit_12
  proof_of_count_upto_safety_wit_13 : count_upto_safety_wit_13
  proof_of_count_upto_safety_wit_14 : count_upto_safety_wit_14
  proof_of_count_upto_safety_wit_15 : count_upto_safety_wit_15
  proof_of_count_upto_safety_wit_16 : count_upto_safety_wit_16
  proof_of_count_upto_safety_wit_17 : count_upto_safety_wit_17
  proof_of_count_upto_partial_solve_wit_1 : count_upto_partial_solve_wit_1
  proof_of_solver_safety_wit_1 : solver_safety_wit_1
  proof_of_solver_safety_wit_2 : solver_safety_wit_2
  proof_of_solver_safety_wit_3 : solver_safety_wit_3
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2
  proof_of_isqrt_safety_wit_3 : isqrt_safety_wit_3
  proof_of_isqrt_safety_wit_9 : isqrt_safety_wit_9
  proof_of_isqrt_safety_wit_10 : isqrt_safety_wit_10
  proof_of_isqrt_entail_wit_1 : isqrt_entail_wit_1
  proof_of_isqrt_entail_wit_2_1 : isqrt_entail_wit_2_1
  proof_of_isqrt_entail_wit_2_2 : isqrt_entail_wit_2_2
  proof_of_isqrt_return_wit_1 : isqrt_return_wit_1
  proof_of_count_upto_safety_wit_3 : count_upto_safety_wit_3
  proof_of_count_upto_safety_wit_4 : count_upto_safety_wit_4
  proof_of_count_upto_safety_wit_7 : count_upto_safety_wit_7
  proof_of_count_upto_entail_wit_1 : count_upto_entail_wit_1
  proof_of_count_upto_entail_wit_2_1 : count_upto_entail_wit_2_1
  proof_of_count_upto_entail_wit_2_2 : count_upto_entail_wit_2_2
  proof_of_count_upto_return_wit_1 : count_upto_return_wit_1
  proof_of_count_upto_return_wit_2 : count_upto_return_wit_2
  proof_of_solver_return_wit_1 : solver_return_wit_1

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P033_1737B_elas_fitness_and_the_luxury_number_goal
