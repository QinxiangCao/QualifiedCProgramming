import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.LLM_bench.Algorithms.sieve_of_eratosthenes.sieve_of_eratosthenes_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.sieve_of_eratosthenes.sieve_of_eratosthenes_goal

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

noncomputable def solve_safety_wit_1 : Prop :=
  forall (initial : (List Int)) (n : Int) (f : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (((@Zlength Int) (initial)) = n)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "f" ) )) # Ptr |-> (f))
  ** (intArray.seg f 1 (n + 1) initial)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_safety_wit_2 : Prop :=
  forall (n : Int) (f : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : (SieveInitPrefix n i current)) ,
  ((( &( "f" ) )) # Ptr |-> (f))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.seg f 1 (n + 1) current)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_safety_wit_3 : Prop :=
  forall (n : Int) (f : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : (SieveInitPrefix n i current)) ,
  (intArray.seg f 1 (n + 1) ((@replace_Znth Int) ((i - 1)) (1) (current)))
  ** ((( &( "f" ) )) # Ptr |-> (f))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solve_safety_wit_4 : Prop :=
  forall (n : Int) (f : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : (SieveInitPrefix n i current)) ,
  (intArray.seg f 1 (n + 1) ((@replace_Znth Int) ((i - 1)) (1) (current)))
  ** ((( &( "f" ) )) # Ptr |-> (f))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_safety_wit_5 : Prop :=
  forall (n : Int) (f : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : (SieveInitPrefix n i current)) ,
  ((( &( "f" ) )) # Ptr |-> (f))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.seg f 1 (n + 1) current)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_safety_wit_6 : Prop :=
  forall (n : Int) (f : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : (SieveInitPrefix n i current)) ,
  ((( &( "f" ) )) # Ptr |-> (f))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.seg f 1 (n + 1) current)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solve_safety_wit_7 : Prop :=
  forall (n : Int) (f : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : (SieveInitPrefix n i current)) ,
  (intArray.seg f 1 (n + 1) ((@replace_Znth Int) ((1 - 1)) ((0 : Int)) (current)))
  ** ((( &( "f" ) )) # Ptr |-> (f))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solve_safety_wit_8 : Prop :=
  forall (n : Int) (f : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : (SieveInitPrefix n i current)) ,
  (intArray.seg f 1 (n + 1) ((@replace_Znth Int) ((1 - 1)) ((0 : Int)) (current)))
  ** ((( &( "f" ) )) # Ptr |-> (f))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_safety_wit_9 : Prop :=
  forall (n : Int) (f : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : (SieveInitPrefix n i current)) ,
  ((( &( "i" ) )) # Int |->_)
  ** (intArray.seg f 1 (n + 1) ((@replace_Znth Int) ((2 - 1)) (1) (((@replace_Znth Int) ((1 - 1)) ((0 : Int)) (current)))))
  ** ((( &( "f" ) )) # Ptr |-> (f))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solve_safety_wit_10 : Prop :=
  forall (n : Int) (f : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (2 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : (SieveStage n i current)) ,
  (intArray.seg f 1 (n + 1) current)
  ** ((( &( "f" ) )) # Ptr |-> (f))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_safety_wit_11 : Prop :=
  forall (n : Int) (f : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth (i - 1) current (0 : Int)) = 1)) (PreH2 : (i <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1))) (PreH7 : (SieveStage n i current)) ,
  ((( &( "j" ) )) # Int |->_)
  ** (intArray.seg f 1 (n + 1) current)
  ** ((( &( "f" ) )) # Ptr |-> (f))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ ((i * 2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i * 2)) ”

noncomputable def solve_safety_wit_12 : Prop :=
  forall (n : Int) (f : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth (i - 1) current (0 : Int)) = 1)) (PreH2 : (i <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1))) (PreH7 : (SieveStage n i current)) ,
  ((( &( "j" ) )) # Int |->_)
  ** (intArray.seg f 1 (n + 1) current)
  ** ((( &( "f" ) )) # Ptr |-> (f))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solve_safety_wit_13 : Prop :=
  forall (n : Int) (f : Int) (current : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (2 <= i)) (PreH5 : (i <= n)) (PreH6 : ((2 * i) <= j)) (PreH7 : (j <= (n + i))) (PreH8 : (SieveMarkState n i j current)) ,
  ((( &( "f" ) )) # Ptr |-> (f))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.seg f 1 (n + 1) current)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solve_safety_wit_14 : Prop :=
  forall (n : Int) (f : Int) (current : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (2 <= i)) (PreH5 : (i <= n)) (PreH6 : ((2 * i) <= j)) (PreH7 : (j <= (n + i))) (PreH8 : (SieveMarkState n i j current)) ,
  (intArray.seg f 1 (n + 1) ((@replace_Znth Int) ((j - 1)) ((0 : Int)) (current)))
  ** ((( &( "f" ) )) # Ptr |-> (f))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((j + i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + i)) ”

noncomputable def solve_safety_wit_15 : Prop :=
  forall (n : Int) (f : Int) (current : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (2 <= i)) (PreH5 : (i <= n)) (PreH6 : ((2 * i) <= j)) (PreH7 : (j <= (n + i))) (PreH8 : (SieveMarkState n i j current)) ,
  ((( &( "f" ) )) # Ptr |-> (f))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.seg f 1 (n + 1) current)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solve_safety_wit_16 : Prop :=
  forall (n : Int) (f : Int) (current : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (2 <= i)) (PreH5 : (i <= n)) (PreH6 : ((2 * i) <= j)) (PreH7 : (j <= (n + i))) (PreH8 : (SieveMarkState n i j current)) ,
  ((( &( "f" ) )) # Ptr |-> (f))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.seg f 1 (n + 1) current)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_safety_wit_17 : Prop :=
  forall (n : Int) (f : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth (i - 1) current (0 : Int)) ≠ 1)) (PreH2 : (i <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1))) (PreH7 : (SieveStage n i current)) ,
  (intArray.seg f 1 (n + 1) current)
  ** ((( &( "f" ) )) # Ptr |-> (f))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solve_safety_wit_18 : Prop :=
  forall (n : Int) (f : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth (i - 1) current (0 : Int)) ≠ 1)) (PreH2 : (i <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1))) (PreH7 : (SieveStage n i current)) ,
  (intArray.seg f 1 (n + 1) current)
  ** ((( &( "f" ) )) # Ptr |-> (f))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_entail_wit_1 : Prop :=
  (
forall (initial : (List Int)) (n : Int) (f : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (((@Zlength Int) (initial)) = n)) ,
  (intArray.seg f 1 (n + 1) initial)
|--
  EX current : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (n + 1)) ” &&
  “ (SieveInitPrefix n 1 current) ”
  &&  (intArray.seg f 1 (n + 1) current)
) ∨
(
forall (initial : (List Int)) (n : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (((@Zlength Int) (initial)) = n)) ,
  TT && emp 
|--
  “ (SieveInitPrefix n 1 initial) ”
  &&  emp
)

noncomputable def solve_entail_wit_1_split_goal_1 : Prop :=
  forall (initial : (List Int)) (n : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (((@Zlength Int) (initial)) = n)) ,
  (SieveInitPrefix n 1 initial)

noncomputable def solve_entail_wit_2 : Prop :=
  (
forall (n : Int) (f : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : (SieveInitPrefix n i current)) ,
  (intArray.seg f 1 (n + 1) ((@replace_Znth Int) ((i - 1)) (1) (current)))
|--
  EX current_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= (n + 1)) ” &&
  “ (SieveInitPrefix n (i + 1) current_2) ”
  &&  (intArray.seg f 1 (n + 1) current_2)
) ∨
(
forall (n : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : (SieveInitPrefix n i current)) ,
  TT && emp 
|--
  “ (SieveInitPrefix n (i + 1) ((@replace_Znth Int) ((i - 1)) (1) (current))) ”
  &&  emp
)

noncomputable def solve_entail_wit_2_split_goal_1 : Prop :=
  forall (n : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : (SieveInitPrefix n i current)) ,
  (SieveInitPrefix n (i + 1) ((@replace_Znth Int) ((i - 1)) (1) (current)))

noncomputable def solve_entail_wit_3 : Prop :=
  (
forall (n : Int) (f : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : (SieveInitPrefix n i current)) ,
  (intArray.seg f 1 (n + 1) ((@replace_Znth Int) ((2 - 1)) (1) (((@replace_Znth Int) ((1 - 1)) ((0 : Int)) (current)))))
|--
  EX current_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (2 <= 2) ” &&
  “ (2 <= (n + 1)) ” &&
  “ (SieveStage n 2 current_2) ”
  &&  (intArray.seg f 1 (n + 1) current_2)
) ∨
(
forall (n : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : (SieveInitPrefix n i current)) ,
  TT && emp 
|--
  “ (SieveStage n 2 ((@replace_Znth Int) ((2 - 1)) (1) (((@replace_Znth Int) ((1 - 1)) ((0 : Int)) (current))))) ”
  &&  emp
)

noncomputable def solve_entail_wit_3_split_goal_1 : Prop :=
  forall (n : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : (SieveInitPrefix n i current)) ,
  (SieveStage n 2 ((@replace_Znth Int) ((2 - 1)) (1) (((@replace_Znth Int) ((1 - 1)) ((0 : Int)) (current)))))

noncomputable def solve_entail_wit_4 : Prop :=
  (
forall (n : Int) (f : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth (i - 1) current (0 : Int)) = 1)) (PreH2 : (i <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1))) (PreH7 : (SieveStage n i current)) ,
  (intArray.seg f 1 (n + 1) current)
|--
  EX current_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (2 <= i) ” &&
  “ (i <= n) ” &&
  “ ((2 * i) <= (i * 2)) ” &&
  “ ((i * 2) <= (n + i)) ” &&
  “ (SieveMarkState n i (i * 2) current_2) ”
  &&  (intArray.seg f 1 (n + 1) current_2)
) ∨
(
forall (n : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth (i - 1) current (0 : Int)) = 1)) (PreH2 : (i <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1))) (PreH7 : (SieveStage n i current)) ,
  TT && emp 
|--
  “ (SieveMarkState n i (i * 2) current) ”
  &&  emp
)

noncomputable def solve_entail_wit_4_split_goal_1 : Prop :=
  forall (n : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth (i - 1) current (0 : Int)) = 1)) (PreH2 : (i <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1))) (PreH7 : (SieveStage n i current)) ,
  (SieveMarkState n i (i * 2) current)

noncomputable def solve_entail_wit_5 : Prop :=
  (
forall (n : Int) (f : Int) (current : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (2 <= i)) (PreH5 : (i <= n)) (PreH6 : ((2 * i) <= j)) (PreH7 : (j <= (n + i))) (PreH8 : (SieveMarkState n i j current)) ,
  (intArray.seg f 1 (n + 1) ((@replace_Znth Int) ((j - 1)) ((0 : Int)) (current)))
|--
  EX current_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (2 <= i) ” &&
  “ (i <= n) ” &&
  “ ((2 * i) <= (j + i)) ” &&
  “ ((j + i) <= (n + i)) ” &&
  “ (SieveMarkState n i (j + i) current_2) ”
  &&  (intArray.seg f 1 (n + 1) current_2)
) ∨
(
forall (n : Int) (current : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (2 <= i)) (PreH5 : (i <= n)) (PreH6 : ((2 * i) <= j)) (PreH7 : (j <= (n + i))) (PreH8 : (SieveMarkState n i j current)) ,
  TT && emp 
|--
  “ (SieveMarkState n i (j + i) ((@replace_Znth Int) ((j - 1)) ((0 : Int)) (current))) ”
  &&  emp
)

noncomputable def solve_entail_wit_5_split_goal_1 : Prop :=
  forall (n : Int) (current : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (2 <= i)) (PreH5 : (i <= n)) (PreH6 : ((2 * i) <= j)) (PreH7 : (j <= (n + i))) (PreH8 : (SieveMarkState n i j current)) ,
  (SieveMarkState n i (j + i) ((@replace_Znth Int) ((j - 1)) ((0 : Int)) (current)))

noncomputable def solve_entail_wit_6_1 : Prop :=
  (
forall (n : Int) (f : Int) (current : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (2 <= i)) (PreH5 : (i <= n)) (PreH6 : ((2 * i) <= j)) (PreH7 : (j <= (n + i))) (PreH8 : (SieveMarkState n i j current)) ,
  (intArray.seg f 1 (n + 1) current)
|--
  EX current_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (2 <= (i + 1)) ” &&
  “ ((i + 1) <= (n + 1)) ” &&
  “ (SieveStage n (i + 1) current_2) ”
  &&  (intArray.seg f 1 (n + 1) current_2)
) ∨
(
forall (n : Int) (current : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (2 <= i)) (PreH5 : (i <= n)) (PreH6 : ((2 * i) <= j)) (PreH7 : (j <= (n + i))) (PreH8 : (SieveMarkState n i j current)) ,
  TT && emp 
|--
  “ (SieveStage n (i + 1) current) ”
  &&  emp
)

noncomputable def solve_entail_wit_6_1_split_goal_1 : Prop :=
  forall (n : Int) (current : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (2 <= i)) (PreH5 : (i <= n)) (PreH6 : ((2 * i) <= j)) (PreH7 : (j <= (n + i))) (PreH8 : (SieveMarkState n i j current)) ,
  (SieveStage n (i + 1) current)

noncomputable def solve_entail_wit_6_2 : Prop :=
  (
forall (n : Int) (f : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth (i - 1) current (0 : Int)) ≠ 1)) (PreH2 : (i <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1))) (PreH7 : (SieveStage n i current)) ,
  (intArray.seg f 1 (n + 1) current)
|--
  EX current_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (2 <= (i + 1)) ” &&
  “ ((i + 1) <= (n + 1)) ” &&
  “ (SieveStage n (i + 1) current_2) ”
  &&  (intArray.seg f 1 (n + 1) current_2)
) ∨
(
forall (n : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth (i - 1) current (0 : Int)) ≠ 1)) (PreH2 : (i <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1))) (PreH7 : (SieveStage n i current)) ,
  TT && emp 
|--
  “ (SieveStage n (i + 1) current) ”
  &&  emp
)

noncomputable def solve_entail_wit_6_2_split_goal_1 : Prop :=
  forall (n : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth (i - 1) current (0 : Int)) ≠ 1)) (PreH2 : (i <= n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (2 <= i)) (PreH6 : (i <= (n + 1))) (PreH7 : (SieveStage n i current)) ,
  (SieveStage n (i + 1) current)

noncomputable def solve_return_wit_1 : Prop :=
  (
forall (n : Int) (f : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (2 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : (SieveStage n i current)) ,
  (intArray.seg f 1 (n + 1) current)
|--
  EX result : (List Int),
  “ (PrimeIndicatorList n result) ”
  &&  (intArray.seg f 1 (n + 1) result)
) ∨
(
forall (n : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (2 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : (SieveStage n i current)) ,
  TT && emp 
|--
  “ (PrimeIndicatorList n current) ”
  &&  emp
)

noncomputable def solve_return_wit_1_split_goal_1 : Prop :=
  forall (n : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (2 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : (SieveStage n i current)) ,
  (PrimeIndicatorList n current)

noncomputable def solve_partial_solve_wit_1 : Prop :=
  forall (n : Int) (f : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : (SieveInitPrefix n i current)) ,
  (intArray.seg f 1 (n + 1) current)
|--
  “ (i <= n) ” &&
  “ (2 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (1 <= i) ” &&
  “ (i <= (n + 1)) ” &&
  “ (SieveInitPrefix n i current) ”
  &&  (((f + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i f i 1 (n + 1) current)

noncomputable def solve_partial_solve_wit_2 : Prop :=
  forall (n : Int) (f : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : (SieveInitPrefix n i current)) ,
  (intArray.seg f 1 (n + 1) current)
|--
  “ (i > n) ” &&
  “ (2 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (1 <= i) ” &&
  “ (i <= (n + 1)) ” &&
  “ (SieveInitPrefix n i current) ”
  &&  (((f + (1 * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i f 1 1 (n + 1) current)

noncomputable def solve_partial_solve_wit_3 : Prop :=
  forall (n : Int) (f : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : (SieveInitPrefix n i current)) ,
  (intArray.seg f 1 (n + 1) ((@replace_Znth Int) ((1 - 1)) ((0 : Int)) (current)))
|--
  “ (i > n) ” &&
  “ (2 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (1 <= i) ” &&
  “ (i <= (n + 1)) ” &&
  “ (SieveInitPrefix n i current) ”
  &&  (((f + (2 * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i f 2 1 (n + 1) ((@replace_Znth Int) ((1 - 1)) ((0 : Int)) (current)))

noncomputable def solve_partial_solve_wit_4 : Prop :=
  forall (n : Int) (f : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (2 <= i)) (PreH5 : (i <= (n + 1))) (PreH6 : (SieveStage n i current)) ,
  (intArray.seg f 1 (n + 1) current)
|--
  “ (i <= n) ” &&
  “ (2 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (2 <= i) ” &&
  “ (i <= (n + 1)) ” &&
  “ (SieveStage n i current) ”
  &&  (((f + (i * sizeof(INT)))) # Int |-> ((Znth (i - 1) current (0 : Int))))
  ** (intArray.missing_i f i 1 (n + 1) current)

noncomputable def solve_partial_solve_wit_5 : Prop :=
  forall (n : Int) (f : Int) (current : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (2 <= i)) (PreH5 : (i <= n)) (PreH6 : ((2 * i) <= j)) (PreH7 : (j <= (n + i))) (PreH8 : (SieveMarkState n i j current)) ,
  (intArray.seg f 1 (n + 1) current)
|--
  “ (j <= n) ” &&
  “ (2 <= n) ” &&
  “ (n <= 1000000000) ” &&
  “ (2 <= i) ” &&
  “ (i <= n) ” &&
  “ ((2 * i) <= j) ” &&
  “ (j <= (n + i)) ” &&
  “ (SieveMarkState n i j current) ”
  &&  (((f + (j * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i f j 1 (n + 1) current)


structure VC_Correct : Type where
  proof_of_solve_safety_wit_1 : solve_safety_wit_1
  proof_of_solve_safety_wit_2 : solve_safety_wit_2
  proof_of_solve_safety_wit_3 : solve_safety_wit_3
  proof_of_solve_safety_wit_4 : solve_safety_wit_4
  proof_of_solve_safety_wit_5 : solve_safety_wit_5
  proof_of_solve_safety_wit_6 : solve_safety_wit_6
  proof_of_solve_safety_wit_7 : solve_safety_wit_7
  proof_of_solve_safety_wit_8 : solve_safety_wit_8
  proof_of_solve_safety_wit_9 : solve_safety_wit_9
  proof_of_solve_safety_wit_10 : solve_safety_wit_10
  proof_of_solve_safety_wit_11 : solve_safety_wit_11
  proof_of_solve_safety_wit_12 : solve_safety_wit_12
  proof_of_solve_safety_wit_13 : solve_safety_wit_13
  proof_of_solve_safety_wit_14 : solve_safety_wit_14
  proof_of_solve_safety_wit_15 : solve_safety_wit_15
  proof_of_solve_safety_wit_16 : solve_safety_wit_16
  proof_of_solve_safety_wit_17 : solve_safety_wit_17
  proof_of_solve_safety_wit_18 : solve_safety_wit_18
  proof_of_solve_partial_solve_wit_1 : solve_partial_solve_wit_1
  proof_of_solve_partial_solve_wit_2 : solve_partial_solve_wit_2
  proof_of_solve_partial_solve_wit_3 : solve_partial_solve_wit_3
  proof_of_solve_partial_solve_wit_4 : solve_partial_solve_wit_4
  proof_of_solve_partial_solve_wit_5 : solve_partial_solve_wit_5
  proof_of_solve_entail_wit_1 : solve_entail_wit_1
  proof_of_solve_entail_wit_2 : solve_entail_wit_2
  proof_of_solve_entail_wit_3 : solve_entail_wit_3
  proof_of_solve_entail_wit_4 : solve_entail_wit_4
  proof_of_solve_entail_wit_5 : solve_entail_wit_5
  proof_of_solve_entail_wit_6_1 : solve_entail_wit_6_1
  proof_of_solve_entail_wit_6_2 : solve_entail_wit_6_2
  proof_of_solve_return_wit_1 : solve_return_wit_1

end SimpleC.EE.LLM_bench.Algorithms.sieve_of_eratosthenes.sieve_of_eratosthenes_goal
