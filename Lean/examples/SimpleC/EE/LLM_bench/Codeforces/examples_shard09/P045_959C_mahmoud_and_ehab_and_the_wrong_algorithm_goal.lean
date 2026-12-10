import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P045_959C_mahmoud_and_ehab_and_the_wrong_algorithm_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P045_959C_mahmoud_and_ehab_and_the_wrong_algorithm_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes
open SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P045_959C_mahmoud_and_ehab_and_the_wrong_algorithm_lib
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

noncomputable def solver_safety_wit_1 : Prop :=
  forall (n : Int) (eu : Int) (ev : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** (intArray.undef_full eu (n - 1))
  ** (intArray.undef_full ev (n - 1))
|--
  “ (6 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 6) ”

noncomputable def solver_safety_wit_2 : Prop :=
  forall (n : Int) (eu : Int) (ev : Int) ,
forall (PreH1 : (n < 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** (intArray.undef_full eu (n - 1))
  ** (intArray.undef_full ev (n - 1))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_3 : Prop :=
  forall (n : Int) (eu : Int) (ev : Int) ,
forall (PreH1 : (n >= 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) ,
  ((( &( "m" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** (intArray.undef_full eu (n - 1))
  ** (intArray.undef_full ev (n - 1))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_4 : Prop :=
  forall (n : Int) (eu : Int) (ev : Int) ,
forall (PreH1 : (n >= 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) ,
  ((( &( "m" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** (intArray.undef_full eu (n - 1))
  ** (intArray.undef_full ev (n - 1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_5 : Prop :=
  forall (n : Int) (eu : Int) (ev : Int) ,
forall (PreH1 : (n >= 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) ,
  (((eu + ((0 : Int) * sizeof(INT)))) # Int |-> (1))
  ** (intArray.undef_seg eu 1 (n - 1))
  ** ((( &( "m" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** (intArray.undef_full ev (n - 1))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_6 : Prop :=
  forall (n : Int) (eu : Int) (ev : Int) ,
forall (PreH1 : (n >= 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) ,
  (((ev + ((0 : Int) * sizeof(INT)))) # Int |-> (2))
  ** (intArray.undef_seg ev 1 (n - 1))
  ** (((eu + ((0 : Int) * sizeof(INT)))) # Int |-> (1))
  ** (intArray.undef_seg eu 1 (n - 1))
  ** ((( &( "m" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
|--
  “ (((0 : Int) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((0 : Int) + 1)) ”

noncomputable def solver_safety_wit_7 : Prop :=
  forall (n : Int) (eu : Int) (ev : Int) ,
forall (PreH1 : (n >= 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) ,
  (((ev + ((0 : Int) * sizeof(INT)))) # Int |-> (2))
  ** (intArray.undef_seg ev 1 (n - 1))
  ** (((eu + ((0 : Int) * sizeof(INT)))) # Int |-> (1))
  ** (intArray.undef_seg eu 1 (n - 1))
  ** ((( &( "m" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_8 : Prop :=
  forall (n : Int) (eu : Int) (ev : Int) ,
forall (PreH1 : (n >= 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) ,
  (((ev + ((0 : Int) * sizeof(INT)))) # Int |-> (2))
  ** (intArray.undef_seg ev 1 (n - 1))
  ** (((eu + ((0 : Int) * sizeof(INT)))) # Int |-> (1))
  ** (intArray.undef_seg eu 1 (n - 1))
  ** ((( &( "m" ) )) # Int |-> (((0 : Int) + 1)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_9 : Prop :=
  forall (n : Int) (eu : Int) (ev : Int) ,
forall (PreH1 : (n >= 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) ,
  (intArray.undef_seg eu (1 + 1) (n - 1))
  ** (((eu + (((0 : Int) + 1) * sizeof(INT)))) # Int |-> (1))
  ** (((ev + ((0 : Int) * sizeof(INT)))) # Int |-> (2))
  ** (intArray.undef_seg ev 1 (n - 1))
  ** (((eu + ((0 : Int) * sizeof(INT)))) # Int |-> (1))
  ** ((( &( "m" ) )) # Int |-> (((0 : Int) + 1)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
|--
  “ (3 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 3) ”

noncomputable def solver_safety_wit_10 : Prop :=
  forall (n : Int) (eu : Int) (ev : Int) ,
forall (PreH1 : (n >= 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) ,
  (intArray.undef_seg ev (1 + 1) (n - 1))
  ** (((ev + (((0 : Int) + 1) * sizeof(INT)))) # Int |-> (3))
  ** (intArray.undef_seg eu (1 + 1) (n - 1))
  ** (((eu + (((0 : Int) + 1) * sizeof(INT)))) # Int |-> (1))
  ** (((ev + ((0 : Int) * sizeof(INT)))) # Int |-> (2))
  ** (((eu + ((0 : Int) * sizeof(INT)))) # Int |-> (1))
  ** ((( &( "m" ) )) # Int |-> (((0 : Int) + 1)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
|--
  “ ((((0 : Int) + 1) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((0 : Int) + 1) + 1)) ”

noncomputable def solver_safety_wit_11 : Prop :=
  forall (n : Int) (eu : Int) (ev : Int) ,
forall (PreH1 : (n >= 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) ,
  (intArray.undef_seg ev (1 + 1) (n - 1))
  ** (((ev + (((0 : Int) + 1) * sizeof(INT)))) # Int |-> (3))
  ** (intArray.undef_seg eu (1 + 1) (n - 1))
  ** (((eu + (((0 : Int) + 1) * sizeof(INT)))) # Int |-> (1))
  ** (((ev + ((0 : Int) * sizeof(INT)))) # Int |-> (2))
  ** (((eu + ((0 : Int) * sizeof(INT)))) # Int |-> (1))
  ** ((( &( "m" ) )) # Int |-> (((0 : Int) + 1)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_12 : Prop :=
  forall (n : Int) (eu : Int) (ev : Int) ,
forall (PreH1 : (n >= 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) ,
  (intArray.undef_seg ev (1 + 1) (n - 1))
  ** (((ev + (((0 : Int) + 1) * sizeof(INT)))) # Int |-> (3))
  ** (intArray.undef_seg eu (1 + 1) (n - 1))
  ** (((eu + (((0 : Int) + 1) * sizeof(INT)))) # Int |-> (1))
  ** (((ev + ((0 : Int) * sizeof(INT)))) # Int |-> (2))
  ** (((eu + ((0 : Int) * sizeof(INT)))) # Int |-> (1))
  ** ((( &( "m" ) )) # Int |-> ((((0 : Int) + 1) + 1)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_13 : Prop :=
  forall (n : Int) (eu : Int) (ev : Int) ,
forall (PreH1 : (n >= 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) ,
  (intArray.undef_seg eu ((1 + 1) + 1) (n - 1))
  ** (((eu + ((((0 : Int) + 1) + 1) * sizeof(INT)))) # Int |-> (1))
  ** (intArray.undef_seg ev (1 + 1) (n - 1))
  ** (((ev + (((0 : Int) + 1) * sizeof(INT)))) # Int |-> (3))
  ** (((eu + (((0 : Int) + 1) * sizeof(INT)))) # Int |-> (1))
  ** (((ev + ((0 : Int) * sizeof(INT)))) # Int |-> (2))
  ** (((eu + ((0 : Int) * sizeof(INT)))) # Int |-> (1))
  ** ((( &( "m" ) )) # Int |-> ((((0 : Int) + 1) + 1)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
|--
  “ (4 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 4) ”

noncomputable def solver_safety_wit_14 : Prop :=
  forall (n : Int) (eu : Int) (ev : Int) ,
forall (PreH1 : (n >= 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) ,
  (intArray.undef_seg ev ((1 + 1) + 1) (n - 1))
  ** (((ev + ((((0 : Int) + 1) + 1) * sizeof(INT)))) # Int |-> (4))
  ** (intArray.undef_seg eu ((1 + 1) + 1) (n - 1))
  ** (((eu + ((((0 : Int) + 1) + 1) * sizeof(INT)))) # Int |-> (1))
  ** (((ev + (((0 : Int) + 1) * sizeof(INT)))) # Int |-> (3))
  ** (((eu + (((0 : Int) + 1) * sizeof(INT)))) # Int |-> (1))
  ** (((ev + ((0 : Int) * sizeof(INT)))) # Int |-> (2))
  ** (((eu + ((0 : Int) * sizeof(INT)))) # Int |-> (1))
  ** ((( &( "m" ) )) # Int |-> ((((0 : Int) + 1) + 1)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
|--
  “ (((((0 : Int) + 1) + 1) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((((0 : Int) + 1) + 1) + 1)) ”

noncomputable def solver_safety_wit_15 : Prop :=
  forall (n : Int) (eu : Int) (ev : Int) ,
forall (PreH1 : (n >= 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) ,
  (intArray.undef_seg ev ((1 + 1) + 1) (n - 1))
  ** (((ev + ((((0 : Int) + 1) + 1) * sizeof(INT)))) # Int |-> (4))
  ** (intArray.undef_seg eu ((1 + 1) + 1) (n - 1))
  ** (((eu + ((((0 : Int) + 1) + 1) * sizeof(INT)))) # Int |-> (1))
  ** (((ev + (((0 : Int) + 1) * sizeof(INT)))) # Int |-> (3))
  ** (((eu + (((0 : Int) + 1) * sizeof(INT)))) # Int |-> (1))
  ** (((ev + ((0 : Int) * sizeof(INT)))) # Int |-> (2))
  ** (((eu + ((0 : Int) * sizeof(INT)))) # Int |-> (1))
  ** ((( &( "m" ) )) # Int |-> ((((0 : Int) + 1) + 1)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_16 : Prop :=
  forall (n : Int) (eu : Int) (ev : Int) ,
forall (PreH1 : (n >= 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) ,
  (intArray.undef_seg ev ((1 + 1) + 1) (n - 1))
  ** (((ev + ((((0 : Int) + 1) + 1) * sizeof(INT)))) # Int |-> (4))
  ** (intArray.undef_seg eu ((1 + 1) + 1) (n - 1))
  ** (((eu + ((((0 : Int) + 1) + 1) * sizeof(INT)))) # Int |-> (1))
  ** (((ev + (((0 : Int) + 1) * sizeof(INT)))) # Int |-> (3))
  ** (((eu + (((0 : Int) + 1) * sizeof(INT)))) # Int |-> (1))
  ** (((ev + ((0 : Int) * sizeof(INT)))) # Int |-> (2))
  ** (((eu + ((0 : Int) * sizeof(INT)))) # Int |-> (1))
  ** ((( &( "m" ) )) # Int |-> (((((0 : Int) + 1) + 1) + 1)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_17 : Prop :=
  forall (n : Int) (eu : Int) (ev : Int) ,
forall (PreH1 : (n >= 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) ,
  (intArray.undef_seg eu (((1 + 1) + 1) + 1) (n - 1))
  ** (((eu + (((((0 : Int) + 1) + 1) + 1) * sizeof(INT)))) # Int |-> (2))
  ** (intArray.undef_seg ev ((1 + 1) + 1) (n - 1))
  ** (((ev + ((((0 : Int) + 1) + 1) * sizeof(INT)))) # Int |-> (4))
  ** (((eu + ((((0 : Int) + 1) + 1) * sizeof(INT)))) # Int |-> (1))
  ** (((ev + (((0 : Int) + 1) * sizeof(INT)))) # Int |-> (3))
  ** (((eu + (((0 : Int) + 1) * sizeof(INT)))) # Int |-> (1))
  ** (((ev + ((0 : Int) * sizeof(INT)))) # Int |-> (2))
  ** (((eu + ((0 : Int) * sizeof(INT)))) # Int |-> (1))
  ** ((( &( "m" ) )) # Int |-> (((((0 : Int) + 1) + 1) + 1)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
|--
  “ (5 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 5) ”

noncomputable def solver_safety_wit_18 : Prop :=
  forall (n : Int) (eu : Int) (ev : Int) ,
forall (PreH1 : (n >= 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) ,
  (intArray.undef_seg ev (((1 + 1) + 1) + 1) (n - 1))
  ** (((ev + (((((0 : Int) + 1) + 1) + 1) * sizeof(INT)))) # Int |-> (5))
  ** (intArray.undef_seg eu (((1 + 1) + 1) + 1) (n - 1))
  ** (((eu + (((((0 : Int) + 1) + 1) + 1) * sizeof(INT)))) # Int |-> (2))
  ** (((ev + ((((0 : Int) + 1) + 1) * sizeof(INT)))) # Int |-> (4))
  ** (((eu + ((((0 : Int) + 1) + 1) * sizeof(INT)))) # Int |-> (1))
  ** (((ev + (((0 : Int) + 1) * sizeof(INT)))) # Int |-> (3))
  ** (((eu + (((0 : Int) + 1) * sizeof(INT)))) # Int |-> (1))
  ** (((ev + ((0 : Int) * sizeof(INT)))) # Int |-> (2))
  ** (((eu + ((0 : Int) * sizeof(INT)))) # Int |-> (1))
  ** ((( &( "m" ) )) # Int |-> (((((0 : Int) + 1) + 1) + 1)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
|--
  “ ((((((0 : Int) + 1) + 1) + 1) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((((0 : Int) + 1) + 1) + 1) + 1)) ”

noncomputable def solver_safety_wit_19 : Prop :=
  forall (n : Int) (eu : Int) (ev : Int) ,
forall (PreH1 : (n >= 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) ,
  (intArray.undef_seg ev (((1 + 1) + 1) + 1) (n - 1))
  ** (((ev + (((((0 : Int) + 1) + 1) + 1) * sizeof(INT)))) # Int |-> (5))
  ** (intArray.undef_seg eu (((1 + 1) + 1) + 1) (n - 1))
  ** (((eu + (((((0 : Int) + 1) + 1) + 1) * sizeof(INT)))) # Int |-> (2))
  ** (((ev + ((((0 : Int) + 1) + 1) * sizeof(INT)))) # Int |-> (4))
  ** (((eu + ((((0 : Int) + 1) + 1) * sizeof(INT)))) # Int |-> (1))
  ** (((ev + (((0 : Int) + 1) * sizeof(INT)))) # Int |-> (3))
  ** (((eu + (((0 : Int) + 1) * sizeof(INT)))) # Int |-> (1))
  ** (((ev + ((0 : Int) * sizeof(INT)))) # Int |-> (2))
  ** (((eu + ((0 : Int) * sizeof(INT)))) # Int |-> (1))
  ** ((( &( "m" ) )) # Int |-> (((((0 : Int) + 1) + 1) + 1)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_20 : Prop :=
  forall (n : Int) (eu : Int) (ev : Int) ,
forall (PreH1 : (n >= 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) ,
  (intArray.undef_seg ev (((1 + 1) + 1) + 1) (n - 1))
  ** (((ev + (((((0 : Int) + 1) + 1) + 1) * sizeof(INT)))) # Int |-> (5))
  ** (intArray.undef_seg eu (((1 + 1) + 1) + 1) (n - 1))
  ** (((eu + (((((0 : Int) + 1) + 1) + 1) * sizeof(INT)))) # Int |-> (2))
  ** (((ev + ((((0 : Int) + 1) + 1) * sizeof(INT)))) # Int |-> (4))
  ** (((eu + ((((0 : Int) + 1) + 1) * sizeof(INT)))) # Int |-> (1))
  ** (((ev + (((0 : Int) + 1) * sizeof(INT)))) # Int |-> (3))
  ** (((eu + (((0 : Int) + 1) * sizeof(INT)))) # Int |-> (1))
  ** (((ev + ((0 : Int) * sizeof(INT)))) # Int |-> (2))
  ** (((eu + ((0 : Int) * sizeof(INT)))) # Int |-> (1))
  ** ((( &( "m" ) )) # Int |-> ((((((0 : Int) + 1) + 1) + 1) + 1)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_21 : Prop :=
  forall (n : Int) (eu : Int) (ev : Int) ,
forall (PreH1 : (n >= 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) ,
  (intArray.undef_seg eu ((((1 + 1) + 1) + 1) + 1) (n - 1))
  ** (((eu + ((((((0 : Int) + 1) + 1) + 1) + 1) * sizeof(INT)))) # Int |-> (2))
  ** (intArray.undef_seg ev (((1 + 1) + 1) + 1) (n - 1))
  ** (((ev + (((((0 : Int) + 1) + 1) + 1) * sizeof(INT)))) # Int |-> (5))
  ** (((eu + (((((0 : Int) + 1) + 1) + 1) * sizeof(INT)))) # Int |-> (2))
  ** (((ev + ((((0 : Int) + 1) + 1) * sizeof(INT)))) # Int |-> (4))
  ** (((eu + ((((0 : Int) + 1) + 1) * sizeof(INT)))) # Int |-> (1))
  ** (((ev + (((0 : Int) + 1) * sizeof(INT)))) # Int |-> (3))
  ** (((eu + (((0 : Int) + 1) * sizeof(INT)))) # Int |-> (1))
  ** (((ev + ((0 : Int) * sizeof(INT)))) # Int |-> (2))
  ** (((eu + ((0 : Int) * sizeof(INT)))) # Int |-> (1))
  ** ((( &( "m" ) )) # Int |-> ((((((0 : Int) + 1) + 1) + 1) + 1)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
|--
  “ (6 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 6) ”

noncomputable def solver_safety_wit_22 : Prop :=
  forall (n : Int) (eu : Int) (ev : Int) ,
forall (PreH1 : (n >= 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) ,
  (intArray.undef_seg ev ((((1 + 1) + 1) + 1) + 1) (n - 1))
  ** (((ev + ((((((0 : Int) + 1) + 1) + 1) + 1) * sizeof(INT)))) # Int |-> (6))
  ** (intArray.undef_seg eu ((((1 + 1) + 1) + 1) + 1) (n - 1))
  ** (((eu + ((((((0 : Int) + 1) + 1) + 1) + 1) * sizeof(INT)))) # Int |-> (2))
  ** (((ev + (((((0 : Int) + 1) + 1) + 1) * sizeof(INT)))) # Int |-> (5))
  ** (((eu + (((((0 : Int) + 1) + 1) + 1) * sizeof(INT)))) # Int |-> (2))
  ** (((ev + ((((0 : Int) + 1) + 1) * sizeof(INT)))) # Int |-> (4))
  ** (((eu + ((((0 : Int) + 1) + 1) * sizeof(INT)))) # Int |-> (1))
  ** (((ev + (((0 : Int) + 1) * sizeof(INT)))) # Int |-> (3))
  ** (((eu + (((0 : Int) + 1) * sizeof(INT)))) # Int |-> (1))
  ** (((ev + ((0 : Int) * sizeof(INT)))) # Int |-> (2))
  ** (((eu + ((0 : Int) * sizeof(INT)))) # Int |-> (1))
  ** ((( &( "m" ) )) # Int |-> ((((((0 : Int) + 1) + 1) + 1) + 1)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
|--
  “ (((((((0 : Int) + 1) + 1) + 1) + 1) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((((((0 : Int) + 1) + 1) + 1) + 1) + 1)) ”

noncomputable def solver_safety_wit_23 : Prop :=
  forall (n : Int) (eu : Int) (ev : Int) ,
forall (PreH1 : (n >= 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) ,
  (intArray.undef_seg ev ((((1 + 1) + 1) + 1) + 1) (n - 1))
  ** (((ev + ((((((0 : Int) + 1) + 1) + 1) + 1) * sizeof(INT)))) # Int |-> (6))
  ** (intArray.undef_seg eu ((((1 + 1) + 1) + 1) + 1) (n - 1))
  ** (((eu + ((((((0 : Int) + 1) + 1) + 1) + 1) * sizeof(INT)))) # Int |-> (2))
  ** (((ev + (((((0 : Int) + 1) + 1) + 1) * sizeof(INT)))) # Int |-> (5))
  ** (((eu + (((((0 : Int) + 1) + 1) + 1) * sizeof(INT)))) # Int |-> (2))
  ** (((ev + ((((0 : Int) + 1) + 1) * sizeof(INT)))) # Int |-> (4))
  ** (((eu + ((((0 : Int) + 1) + 1) * sizeof(INT)))) # Int |-> (1))
  ** (((ev + (((0 : Int) + 1) * sizeof(INT)))) # Int |-> (3))
  ** (((eu + (((0 : Int) + 1) * sizeof(INT)))) # Int |-> (1))
  ** (((ev + ((0 : Int) * sizeof(INT)))) # Int |-> (2))
  ** (((eu + ((0 : Int) * sizeof(INT)))) # Int |-> (1))
  ** ((( &( "m" ) )) # Int |-> ((((((0 : Int) + 1) + 1) + 1) + 1)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_24 : Prop :=
  forall (n : Int) (eu : Int) (ev : Int) ,
forall (PreH1 : (n >= 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) ,
  ((( &( "v" ) )) # Int |->_)
  ** (intArray.undef_seg ev ((((1 + 1) + 1) + 1) + 1) (n - 1))
  ** (((ev + ((((((0 : Int) + 1) + 1) + 1) + 1) * sizeof(INT)))) # Int |-> (6))
  ** (intArray.undef_seg eu ((((1 + 1) + 1) + 1) + 1) (n - 1))
  ** (((eu + ((((((0 : Int) + 1) + 1) + 1) + 1) * sizeof(INT)))) # Int |-> (2))
  ** (((ev + (((((0 : Int) + 1) + 1) + 1) * sizeof(INT)))) # Int |-> (5))
  ** (((eu + (((((0 : Int) + 1) + 1) + 1) * sizeof(INT)))) # Int |-> (2))
  ** (((ev + ((((0 : Int) + 1) + 1) * sizeof(INT)))) # Int |-> (4))
  ** (((eu + ((((0 : Int) + 1) + 1) * sizeof(INT)))) # Int |-> (1))
  ** (((ev + (((0 : Int) + 1) * sizeof(INT)))) # Int |-> (3))
  ** (((eu + (((0 : Int) + 1) * sizeof(INT)))) # Int |-> (1))
  ** (((ev + ((0 : Int) * sizeof(INT)))) # Int |-> (2))
  ** (((eu + ((0 : Int) * sizeof(INT)))) # Int |-> (1))
  ** ((( &( "m" ) )) # Int |-> (((((((0 : Int) + 1) + 1) + 1) + 1) + 1)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
|--
  “ (7 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 7) ”

noncomputable def solver_safety_wit_25 : Prop :=
  forall (n : Int) (eu : Int) (ev : Int) (v : Int) (m : Int) (us : (List Int)) (vs : (List Int)) ,
forall (PreH1 : (v <= n)) (PreH2 : (6 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (7 <= v)) (PreH5 : (v <= (n + 1))) (PreH6 : (m = (v - 2))) (PreH7 : (((@Zlength Int) (us)) = m)) (PreH8 : (((@Zlength Int) (vs)) = m)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((i = 3) ∨ (i = 4)) -> ((Znth i us (0 : Int)) = 2)) ∧ (((i ≠ 3) ∧ (i ≠ 4)) -> ((Znth i us (0 : Int)) = 1))) ∧ ((Znth i vs (0 : Int)) = (i + 2))))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.seg eu (0 : Int) m us)
  ** (intArray.undef_seg eu m (n - 1))
  ** (intArray.seg ev (0 : Int) m vs)
  ** (intArray.undef_seg ev m (n - 1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_26 : Prop :=
  forall (n : Int) (eu : Int) (ev : Int) (v : Int) (m : Int) (us : (List Int)) (vs : (List Int)) ,
forall (PreH1 : (v <= n)) (PreH2 : (6 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (7 <= v)) (PreH5 : (v <= (n + 1))) (PreH6 : (m = (v - 2))) (PreH7 : (((@Zlength Int) (us)) = m)) (PreH8 : (((@Zlength Int) (vs)) = m)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((i = 3) ∨ (i = 4)) -> ((Znth i us (0 : Int)) = 2)) ∧ (((i ≠ 3) ∧ (i ≠ 4)) -> ((Znth i us (0 : Int)) = 1))) ∧ ((Znth i vs (0 : Int)) = (i + 2))))) ,
  (intArray.seg ev (0 : Int) (m + 1) (vs ++ (v :: (@List.nil Int))))
  ** (intArray.undef_seg ev (m + 1) (n - 1))
  ** (intArray.seg eu (0 : Int) (m + 1) (us ++ (1 :: (@List.nil Int))))
  ** (intArray.undef_seg eu (m + 1) (n - 1))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "m" ) )) # Int |-> (m))
|--
  “ ((m + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (m + 1)) ”

noncomputable def solver_safety_wit_27 : Prop :=
  forall (n : Int) (eu : Int) (ev : Int) (v : Int) (m : Int) (us : (List Int)) (vs : (List Int)) ,
forall (PreH1 : (v <= n)) (PreH2 : (6 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (7 <= v)) (PreH5 : (v <= (n + 1))) (PreH6 : (m = (v - 2))) (PreH7 : (((@Zlength Int) (us)) = m)) (PreH8 : (((@Zlength Int) (vs)) = m)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((i = 3) ∨ (i = 4)) -> ((Znth i us (0 : Int)) = 2)) ∧ (((i ≠ 3) ∧ (i ≠ 4)) -> ((Znth i us (0 : Int)) = 1))) ∧ ((Znth i vs (0 : Int)) = (i + 2))))) ,
  (intArray.seg ev (0 : Int) (m + 1) (vs ++ (v :: (@List.nil Int))))
  ** (intArray.undef_seg ev (m + 1) (n - 1))
  ** (intArray.seg eu (0 : Int) (m + 1) (us ++ (1 :: (@List.nil Int))))
  ** (intArray.undef_seg eu (m + 1) (n - 1))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "m" ) )) # Int |-> (m))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_28 : Prop :=
  forall (n : Int) (eu : Int) (ev : Int) (v : Int) (m : Int) (us : (List Int)) (vs : (List Int)) ,
forall (PreH1 : (v <= n)) (PreH2 : (6 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (7 <= v)) (PreH5 : (v <= (n + 1))) (PreH6 : (m = (v - 2))) (PreH7 : (((@Zlength Int) (us)) = m)) (PreH8 : (((@Zlength Int) (vs)) = m)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((i = 3) ∨ (i = 4)) -> ((Znth i us (0 : Int)) = 2)) ∧ (((i ≠ 3) ∧ (i ≠ 4)) -> ((Znth i us (0 : Int)) = 1))) ∧ ((Znth i vs (0 : Int)) = (i + 2))))) ,
  (intArray.seg ev (0 : Int) (m + 1) (vs ++ (v :: (@List.nil Int))))
  ** (intArray.undef_seg ev (m + 1) (n - 1))
  ** (intArray.seg eu (0 : Int) (m + 1) (us ++ (1 :: (@List.nil Int))))
  ** (intArray.undef_seg eu (m + 1) (n - 1))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "m" ) )) # Int |-> ((m + 1)))
|--
  “ ((v + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (v + 1)) ”

noncomputable def solver_safety_wit_29 : Prop :=
  forall (n : Int) (eu : Int) (ev : Int) (v : Int) (m : Int) (us : (List Int)) (vs : (List Int)) ,
forall (PreH1 : (v <= n)) (PreH2 : (6 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (7 <= v)) (PreH5 : (v <= (n + 1))) (PreH6 : (m = (v - 2))) (PreH7 : (((@Zlength Int) (us)) = m)) (PreH8 : (((@Zlength Int) (vs)) = m)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((i = 3) ∨ (i = 4)) -> ((Znth i us (0 : Int)) = 2)) ∧ (((i ≠ 3) ∧ (i ≠ 4)) -> ((Znth i us (0 : Int)) = 1))) ∧ ((Znth i vs (0 : Int)) = (i + 2))))) ,
  (intArray.seg ev (0 : Int) (m + 1) (vs ++ (v :: (@List.nil Int))))
  ** (intArray.undef_seg ev (m + 1) (n - 1))
  ** (intArray.seg eu (0 : Int) (m + 1) (us ++ (1 :: (@List.nil Int))))
  ** (intArray.undef_seg eu (m + 1) (n - 1))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "m" ) )) # Int |-> ((m + 1)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_30 : Prop :=
  forall (n : Int) (eu : Int) (ev : Int) (v : Int) (m : Int) (us : (List Int)) (vs : (List Int)) ,
forall (PreH1 : (v > n)) (PreH2 : (6 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (7 <= v)) (PreH5 : (v <= (n + 1))) (PreH6 : (m = (v - 2))) (PreH7 : (((@Zlength Int) (us)) = m)) (PreH8 : (((@Zlength Int) (vs)) = m)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((i = 3) ∨ (i = 4)) -> ((Znth i us (0 : Int)) = 2)) ∧ (((i ≠ 3) ∧ (i ≠ 4)) -> ((Znth i us (0 : Int)) = 1))) ∧ ((Znth i vs (0 : Int)) = (i + 2))))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "eu" ) )) # Ptr |-> (eu))
  ** ((( &( "ev" ) )) # Ptr |-> (ev))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.seg eu (0 : Int) m us)
  ** (intArray.undef_seg eu m (n - 1))
  ** (intArray.seg ev (0 : Int) m vs)
  ** (intArray.undef_seg ev m (n - 1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 : Prop :=
  (
forall (n : Int) (eu : Int) (ev : Int) ,
forall (PreH1 : (n >= 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) ,
  (intArray.undef_seg ev ((((1 + 1) + 1) + 1) + 1) (n - 1))
  ** (((ev + ((((((0 : Int) + 1) + 1) + 1) + 1) * sizeof(INT)))) # Int |-> (6))
  ** (intArray.undef_seg eu ((((1 + 1) + 1) + 1) + 1) (n - 1))
  ** (((eu + ((((((0 : Int) + 1) + 1) + 1) + 1) * sizeof(INT)))) # Int |-> (2))
  ** (((ev + (((((0 : Int) + 1) + 1) + 1) * sizeof(INT)))) # Int |-> (5))
  ** (((eu + (((((0 : Int) + 1) + 1) + 1) * sizeof(INT)))) # Int |-> (2))
  ** (((ev + ((((0 : Int) + 1) + 1) * sizeof(INT)))) # Int |-> (4))
  ** (((eu + ((((0 : Int) + 1) + 1) * sizeof(INT)))) # Int |-> (1))
  ** (((ev + (((0 : Int) + 1) * sizeof(INT)))) # Int |-> (3))
  ** (((eu + (((0 : Int) + 1) * sizeof(INT)))) # Int |-> (1))
  ** (((ev + ((0 : Int) * sizeof(INT)))) # Int |-> (2))
  ** (((eu + ((0 : Int) * sizeof(INT)))) # Int |-> (1))
|--
  EX us : (List Int), EX vs : (List Int),
  “ (6 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (7 <= 7) ” &&
  “ (7 <= (n + 1)) ” &&
  “ (((((((0 : Int) + 1) + 1) + 1) + 1) + 1) = (7 - 2)) ” &&
  “ (((@Zlength Int) (us)) = ((((((0 : Int) + 1) + 1) + 1) + 1) + 1)) ” &&
  “ (((@Zlength Int) (vs)) = ((((((0 : Int) + 1) + 1) + 1) + 1) + 1)) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((((((0 : Int) + 1) + 1) + 1) + 1) + 1))) -> (((((i = 3) ∨ (i = 4)) -> ((Znth i us (0 : Int)) = 2)) ∧ (((i ≠ 3) ∧ (i ≠ 4)) -> ((Znth i us (0 : Int)) = 1))) ∧ ((Znth i vs (0 : Int)) = (i + 2)))) ”
  &&  (intArray.seg eu (0 : Int) ((((((0 : Int) + 1) + 1) + 1) + 1) + 1) us)
  ** (intArray.undef_seg eu ((((((0 : Int) + 1) + 1) + 1) + 1) + 1) (n - 1))
  ** (intArray.seg ev (0 : Int) ((((((0 : Int) + 1) + 1) + 1) + 1) + 1) vs)
  ** (intArray.undef_seg ev ((((((0 : Int) + 1) + 1) + 1) + 1) + 1) (n - 1))
) ∨
(
forall (n : Int) (eu : Int) (ev : Int) ,
forall (PreH1 : (3 <= INT_MAX)) (PreH2 : (1 <= INT_MAX)) (PreH3 : (4 <= INT_MAX)) (PreH4 : (5 <= INT_MAX)) (PreH5 : (2 <= INT_MAX)) (PreH6 : (6 <= INT_MAX)) (PreH7 : (3 >= INT_MIN)) (PreH8 : (1 >= INT_MIN)) (PreH9 : (4 >= INT_MIN)) (PreH10 : (5 >= INT_MIN)) (PreH11 : (2 >= INT_MIN)) (PreH12 : (6 >= INT_MIN)) (PreH13 : (n >= 6)) (PreH14 : (2 <= n)) (PreH15 : (n <= 100000)) ,
  (((ev + ((((((0 : Int) + 1) + 1) + 1) + 1) * sizeof(INT)))) # Int |-> (6))
  ** (((eu + ((((((0 : Int) + 1) + 1) + 1) + 1) * sizeof(INT)))) # Int |-> (2))
  ** (((ev + (((((0 : Int) + 1) + 1) + 1) * sizeof(INT)))) # Int |-> (5))
  ** (((eu + (((((0 : Int) + 1) + 1) + 1) * sizeof(INT)))) # Int |-> (2))
  ** (((ev + ((((0 : Int) + 1) + 1) * sizeof(INT)))) # Int |-> (4))
  ** (((eu + ((((0 : Int) + 1) + 1) * sizeof(INT)))) # Int |-> (1))
  ** (((ev + (((0 : Int) + 1) * sizeof(INT)))) # Int |-> (3))
  ** (((eu + (((0 : Int) + 1) * sizeof(INT)))) # Int |-> (1))
  ** (((ev + ((0 : Int) * sizeof(INT)))) # Int |-> (2))
  ** (((eu + ((0 : Int) * sizeof(INT)))) # Int |-> (1))
|--
  EX us : (List Int), EX vs : (List Int),
  “ (6 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (7 <= 7) ” &&
  “ (7 <= (n + 1)) ” &&
  “ (((((((0 : Int) + 1) + 1) + 1) + 1) + 1) = (7 - 2)) ” &&
  “ (((@Zlength Int) (us)) = ((((((0 : Int) + 1) + 1) + 1) + 1) + 1)) ” &&
  “ (((@Zlength Int) (vs)) = ((((((0 : Int) + 1) + 1) + 1) + 1) + 1)) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((((((0 : Int) + 1) + 1) + 1) + 1) + 1))) -> (((((i = 3) ∨ (i = 4)) -> ((Znth i us (0 : Int)) = 2)) ∧ (((i ≠ 3) ∧ (i ≠ 4)) -> ((Znth i us (0 : Int)) = 1))) ∧ ((Znth i vs (0 : Int)) = (i + 2)))) ”
  &&  (intArray.seg eu (0 : Int) ((((((0 : Int) + 1) + 1) + 1) + 1) + 1) us)
  ** (intArray.seg ev (0 : Int) ((((((0 : Int) + 1) + 1) + 1) + 1) + 1) vs)
)

noncomputable def solver_entail_wit_2 : Prop :=
  (
forall (n : Int) (eu : Int) (ev : Int) (v : Int) (m : Int) (us : (List Int)) (vs : (List Int)) ,
forall (PreH1 : (v <= n)) (PreH2 : (6 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (7 <= v)) (PreH5 : (v <= (n + 1))) (PreH6 : (m = (v - 2))) (PreH7 : (((@Zlength Int) (us)) = m)) (PreH8 : (((@Zlength Int) (vs)) = m)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((i = 3) ∨ (i = 4)) -> ((Znth i us (0 : Int)) = 2)) ∧ (((i ≠ 3) ∧ (i ≠ 4)) -> ((Znth i us (0 : Int)) = 1))) ∧ ((Znth i vs (0 : Int)) = (i + 2))))) ,
  (intArray.seg ev (0 : Int) (m + 1) (vs ++ (v :: (@List.nil Int))))
  ** (intArray.undef_seg ev (m + 1) (n - 1))
  ** (intArray.seg eu (0 : Int) (m + 1) (us ++ (1 :: (@List.nil Int))))
  ** (intArray.undef_seg eu (m + 1) (n - 1))
|--
  EX us_2 : (List Int), EX vs_2 : (List Int),
  “ (6 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (7 <= (v + 1)) ” &&
  “ ((v + 1) <= (n + 1)) ” &&
  “ ((m + 1) = ((v + 1) - 2)) ” &&
  “ (((@Zlength Int) (us_2)) = (m + 1)) ” &&
  “ (((@Zlength Int) (vs_2)) = (m + 1)) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (m + 1))) -> (((((i = 3) ∨ (i = 4)) -> ((Znth i us_2 (0 : Int)) = 2)) ∧ (((i ≠ 3) ∧ (i ≠ 4)) -> ((Znth i us_2 (0 : Int)) = 1))) ∧ ((Znth i vs_2 (0 : Int)) = (i + 2)))) ”
  &&  (intArray.seg eu (0 : Int) (m + 1) us_2)
  ** (intArray.undef_seg eu (m + 1) (n - 1))
  ** (intArray.seg ev (0 : Int) (m + 1) vs_2)
  ** (intArray.undef_seg ev (m + 1) (n - 1))
) ∨
(
forall (n : Int) (v : Int) (m : Int) (us : (List Int)) (vs : (List Int)) ,
forall (PreH1 : (v <= n)) (PreH2 : (6 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (7 <= v)) (PreH5 : (v <= (n + 1))) (PreH6 : (m = (v - 2))) (PreH7 : (((@Zlength Int) (us)) = m)) (PreH8 : (((@Zlength Int) (vs)) = m)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((i = 3) ∨ (i = 4)) -> ((Znth i us (0 : Int)) = 2)) ∧ (((i ≠ 3) ∧ (i ≠ 4)) -> ((Znth i us (0 : Int)) = 1))) ∧ ((Znth i vs (0 : Int)) = (i + 2))))) ,
  TT && emp 
|--
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (m + 1))) -> (((((i = 3) ∨ (i = 4)) -> ((Znth i (us ++ (1 :: (@List.nil Int))) (0 : Int)) = 2)) ∧ (((i ≠ 3) ∧ (i ≠ 4)) -> ((Znth i (us ++ (1 :: (@List.nil Int))) (0 : Int)) = 1))) ∧ ((Znth i (vs ++ (v :: (@List.nil Int))) (0 : Int)) = (i + 2)))) ” &&
  “ (((@Zlength Int) ((vs ++ (v :: (@List.nil Int))))) = ((v - 2) + 1)) ” &&
  “ (((@Zlength Int) ((us ++ (1 :: (@List.nil Int))))) = ((v - 2) + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_split_goal_1 : Prop :=
  forall (n : Int) (v : Int) (m : Int) (us : (List Int)) (vs : (List Int)) ,
forall (PreH1 : (v <= n)) (PreH2 : (6 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (7 <= v)) (PreH5 : (v <= (n + 1))) (PreH6 : (m = (v - 2))) (PreH7 : (((@Zlength Int) (us)) = m)) (PreH8 : (((@Zlength Int) (vs)) = m)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((i = 3) ∨ (i = 4)) -> ((Znth i us (0 : Int)) = 2)) ∧ (((i ≠ 3) ∧ (i ≠ 4)) -> ((Znth i us (0 : Int)) = 1))) ∧ ((Znth i vs (0 : Int)) = (i + 2))))) ,
  forall (i : Int), ((((0 : Int) <= i) ∧ (i < (m + 1))) -> (((((i = 3) ∨ (i = 4)) -> ((Znth i (us ++ (1 :: (@List.nil Int))) (0 : Int)) = 2)) ∧ (((i ≠ 3) ∧ (i ≠ 4)) -> ((Znth i (us ++ (1 :: (@List.nil Int))) (0 : Int)) = 1))) ∧ ((Znth i (vs ++ (v :: (@List.nil Int))) (0 : Int)) = (i + 2))))

noncomputable def solver_entail_wit_2_split_goal_2 : Prop :=
  forall (n : Int) (v : Int) (m : Int) (us : (List Int)) (vs : (List Int)) ,
forall (PreH1 : (v <= n)) (PreH2 : (6 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (7 <= v)) (PreH5 : (v <= (n + 1))) (PreH6 : (m = (v - 2))) (PreH7 : (((@Zlength Int) (us)) = m)) (PreH8 : (((@Zlength Int) (vs)) = m)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((i = 3) ∨ (i = 4)) -> ((Znth i us (0 : Int)) = 2)) ∧ (((i ≠ 3) ∧ (i ≠ 4)) -> ((Znth i us (0 : Int)) = 1))) ∧ ((Znth i vs (0 : Int)) = (i + 2))))) ,
  (((@Zlength Int) ((vs ++ (v :: (@List.nil Int))))) = ((v - 2) + 1))

noncomputable def solver_entail_wit_2_split_goal_3 : Prop :=
  forall (n : Int) (v : Int) (m : Int) (us : (List Int)) (vs : (List Int)) ,
forall (PreH1 : (v <= n)) (PreH2 : (6 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (7 <= v)) (PreH5 : (v <= (n + 1))) (PreH6 : (m = (v - 2))) (PreH7 : (((@Zlength Int) (us)) = m)) (PreH8 : (((@Zlength Int) (vs)) = m)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((i = 3) ∨ (i = 4)) -> ((Znth i us (0 : Int)) = 2)) ∧ (((i ≠ 3) ∧ (i ≠ 4)) -> ((Znth i us (0 : Int)) = 1))) ∧ ((Znth i vs (0 : Int)) = (i + 2))))) ,
  (((@Zlength Int) ((us ++ (1 :: (@List.nil Int))))) = ((v - 2) + 1))

noncomputable def solver_return_wit_1 : Prop :=
  (
forall (n : Int) (eu : Int) (ev : Int) (v : Int) (m : Int) (us : (List Int)) (vs : (List Int)) ,
forall (__default : (Int × Int)),
forall (PreH1 : (v > n)) (PreH2 : (6 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (7 <= v)) (PreH5 : (v <= (n + 1))) (PreH6 : (m = (v - 2))) (PreH7 : (((@Zlength Int) (us)) = m)) (PreH8 : (((@Zlength Int) (vs)) = m)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((i = 3) ∨ (i = 4)) -> ((Znth i us (0 : Int)) = 2)) ∧ (((i ≠ 3) ∧ (i ≠ 4)) -> ((Znth i us (0 : Int)) = 1))) ∧ ((Znth i vs (0 : Int)) = (i + 2))))) ,
  (intArray.seg eu (0 : Int) m us)
  ** (intArray.undef_seg eu m (n - 1))
  ** (intArray.seg ev (0 : Int) m vs)
  ** (intArray.undef_seg ev m (n - 1))
|--
  EX out : ((Option (List (Int × Int))) × (Option (List (Int × Int)))), EX edges : (List (Int × Int)), EX us_2 : (List Int), EX vs_2 : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P045_959C_mahmoud_and_ehab_and_the_wrong_algorithm_lib.Spec  n out) ” &&
  “ (((@Prod.fst (Option (List (Int × Int))) (Option (List (Int × Int)))) (out)) = ((@Option.some (List (Int × Int))) (edges))) ” &&
  “ (1 = 1) ” &&
  “ (((@Zlength (Int × Int)) (edges)) = (n - 1)) ” &&
  “ (((@Zlength Int) (us_2)) = (n - 1)) ” &&
  “ (((@Zlength Int) (vs_2)) = (n - 1)) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (n - 1))) -> (((Znth i us_2 (0 : Int)) = ((@Prod.fst Int Int) ((Znth i edges __default)))) ∧ ((Znth i vs_2 (0 : Int)) = ((@Prod.snd Int Int) ((Znth i edges __default)))))) ”
  &&  (intArray.full eu (n - 1) us_2)
  ** (intArray.full ev (n - 1) vs_2)
) ∨
(
forall (n : Int) (v : Int) (m : Int) (us : (List Int)) (vs : (List Int)) ,
forall (__default : (Int × Int)),
forall (PreH1 : (v > n)) (PreH2 : (6 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (7 <= v)) (PreH5 : (v <= (n + 1))) (PreH6 : (m = (v - 2))) (PreH7 : (((@Zlength Int) (us)) = m)) (PreH8 : (((@Zlength Int) (vs)) = m)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((i = 3) ∨ (i = 4)) -> ((Znth i us (0 : Int)) = 2)) ∧ (((i ≠ 3) ∧ (i ≠ 4)) -> ((Znth i us (0 : Int)) = 1))) ∧ ((Znth i vs (0 : Int)) = (i + 2))))) ,
  TT && emp 
|--
  EX out : ((Option (List (Int × Int))) × (Option (List (Int × Int)))), EX edges : (List (Int × Int)),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P045_959C_mahmoud_and_ehab_and_the_wrong_algorithm_lib.Spec  n out) ” &&
  “ (((@Prod.fst (Option (List (Int × Int))) (Option (List (Int × Int)))) (out)) = ((@Option.some (List (Int × Int))) (edges))) ” &&
  “ (((@Zlength (Int × Int)) (edges)) = (n - 1)) ” &&
  “ (((@Zlength Int) (us)) = (n - 1)) ” &&
  “ (((@Zlength Int) (vs)) = (n - 1)) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (n - 1))) -> (((Znth i us (0 : Int)) = ((@Prod.fst Int Int) ((Znth i edges __default)))) ∧ ((Znth i vs (0 : Int)) = ((@Prod.snd Int Int) ((Znth i edges __default)))))) ”
  &&  emp
)

noncomputable def solver_return_wit_2 : Prop :=
  (
forall (n : Int) (eu : Int) (ev : Int) ,
forall (PreH1 : (n < 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) ,
  (intArray.undef_full eu (n - 1))
  ** (intArray.undef_full ev (n - 1))
|--
  EX out : ((Option (List (Int × Int))) × (Option (List (Int × Int)))),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P045_959C_mahmoud_and_ehab_and_the_wrong_algorithm_lib.Spec  n out) ” &&
  “ (((@Prod.fst (Option (List (Int × Int))) (Option (List (Int × Int)))) (out)) = (@Option.none (List (Int × Int)))) ” &&
  “ ((0 : Int) = (0 : Int)) ”
  &&  (intArray.undef_full eu (n - 1))
  ** (intArray.undef_full ev (n - 1))
) ∨
(
forall (n : Int) ,
forall (PreH1 : (n < 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) ,
  TT && emp 
|--
  EX out : ((Option (List (Int × Int))) × (Option (List (Int × Int)))),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P045_959C_mahmoud_and_ehab_and_the_wrong_algorithm_lib.Spec  n out) ” &&
  “ (((@Prod.fst (Option (List (Int × Int))) (Option (List (Int × Int)))) (out)) = (@Option.none (List (Int × Int)))) ”
  &&  emp
)

noncomputable def solver_partial_solve_wit_1 : Prop :=
  forall (n : Int) (eu : Int) (ev : Int) ,
forall (PreH1 : (n >= 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) ,
  (intArray.undef_full eu (n - 1))
  ** (intArray.undef_full ev (n - 1))
|--
  “ (n >= 6) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100000) ”
  &&  (((eu + ((0 : Int) * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg eu 1 (n - 1))
  ** (intArray.undef_full ev (n - 1))

noncomputable def solver_partial_solve_wit_2 : Prop :=
  forall (n : Int) (eu : Int) (ev : Int) ,
forall (PreH1 : (n >= 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) ,
  (((eu + ((0 : Int) * sizeof(INT)))) # Int |-> (1))
  ** (intArray.undef_seg eu 1 (n - 1))
  ** (intArray.undef_full ev (n - 1))
|--
  “ (n >= 6) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100000) ”
  &&  (((ev + ((0 : Int) * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ev 1 (n - 1))
  ** (((eu + ((0 : Int) * sizeof(INT)))) # Int |-> (1))
  ** (intArray.undef_seg eu 1 (n - 1))

noncomputable def solver_partial_solve_wit_3 : Prop :=
  forall (n : Int) (eu : Int) (ev : Int) ,
forall (PreH1 : (n >= 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) ,
  (((ev + ((0 : Int) * sizeof(INT)))) # Int |-> (2))
  ** (intArray.undef_seg ev 1 (n - 1))
  ** (((eu + ((0 : Int) * sizeof(INT)))) # Int |-> (1))
  ** (intArray.undef_seg eu 1 (n - 1))
|--
  “ (n >= 6) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100000) ”
  &&  (((eu + (((0 : Int) + 1) * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_missing_i eu ((0 : Int) + 1) 1 (n - 1))
  ** (((ev + ((0 : Int) * sizeof(INT)))) # Int |-> (2))
  ** (intArray.undef_seg ev 1 (n - 1))
  ** (((eu + ((0 : Int) * sizeof(INT)))) # Int |-> (1))

noncomputable def solver_partial_solve_wit_4 : Prop :=
  forall (n : Int) (eu : Int) (ev : Int) ,
forall (PreH1 : (n >= 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) ,
  (intArray.undef_seg eu (1 + 1) (n - 1))
  ** (((eu + (((0 : Int) + 1) * sizeof(INT)))) # Int |-> (1))
  ** (((ev + ((0 : Int) * sizeof(INT)))) # Int |-> (2))
  ** (intArray.undef_seg ev 1 (n - 1))
  ** (((eu + ((0 : Int) * sizeof(INT)))) # Int |-> (1))
|--
  “ (n >= 6) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100000) ”
  &&  (((ev + (((0 : Int) + 1) * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_missing_i ev ((0 : Int) + 1) 1 (n - 1))
  ** (intArray.undef_seg eu (1 + 1) (n - 1))
  ** (((eu + (((0 : Int) + 1) * sizeof(INT)))) # Int |-> (1))
  ** (((ev + ((0 : Int) * sizeof(INT)))) # Int |-> (2))
  ** (((eu + ((0 : Int) * sizeof(INT)))) # Int |-> (1))

noncomputable def solver_partial_solve_wit_5 : Prop :=
  forall (n : Int) (eu : Int) (ev : Int) ,
forall (PreH1 : (n >= 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) ,
  (intArray.undef_seg ev (1 + 1) (n - 1))
  ** (((ev + (((0 : Int) + 1) * sizeof(INT)))) # Int |-> (3))
  ** (intArray.undef_seg eu (1 + 1) (n - 1))
  ** (((eu + (((0 : Int) + 1) * sizeof(INT)))) # Int |-> (1))
  ** (((ev + ((0 : Int) * sizeof(INT)))) # Int |-> (2))
  ** (((eu + ((0 : Int) * sizeof(INT)))) # Int |-> (1))
|--
  “ (n >= 6) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100000) ”
  &&  (((eu + ((((0 : Int) + 1) + 1) * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_missing_i eu (((0 : Int) + 1) + 1) (1 + 1) (n - 1))
  ** (intArray.undef_seg ev (1 + 1) (n - 1))
  ** (((ev + (((0 : Int) + 1) * sizeof(INT)))) # Int |-> (3))
  ** (((eu + (((0 : Int) + 1) * sizeof(INT)))) # Int |-> (1))
  ** (((ev + ((0 : Int) * sizeof(INT)))) # Int |-> (2))
  ** (((eu + ((0 : Int) * sizeof(INT)))) # Int |-> (1))

noncomputable def solver_partial_solve_wit_6 : Prop :=
  forall (n : Int) (eu : Int) (ev : Int) ,
forall (PreH1 : (n >= 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) ,
  (intArray.undef_seg eu ((1 + 1) + 1) (n - 1))
  ** (((eu + ((((0 : Int) + 1) + 1) * sizeof(INT)))) # Int |-> (1))
  ** (intArray.undef_seg ev (1 + 1) (n - 1))
  ** (((ev + (((0 : Int) + 1) * sizeof(INT)))) # Int |-> (3))
  ** (((eu + (((0 : Int) + 1) * sizeof(INT)))) # Int |-> (1))
  ** (((ev + ((0 : Int) * sizeof(INT)))) # Int |-> (2))
  ** (((eu + ((0 : Int) * sizeof(INT)))) # Int |-> (1))
|--
  “ (n >= 6) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100000) ”
  &&  (((ev + ((((0 : Int) + 1) + 1) * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_missing_i ev (((0 : Int) + 1) + 1) (1 + 1) (n - 1))
  ** (intArray.undef_seg eu ((1 + 1) + 1) (n - 1))
  ** (((eu + ((((0 : Int) + 1) + 1) * sizeof(INT)))) # Int |-> (1))
  ** (((ev + (((0 : Int) + 1) * sizeof(INT)))) # Int |-> (3))
  ** (((eu + (((0 : Int) + 1) * sizeof(INT)))) # Int |-> (1))
  ** (((ev + ((0 : Int) * sizeof(INT)))) # Int |-> (2))
  ** (((eu + ((0 : Int) * sizeof(INT)))) # Int |-> (1))

noncomputable def solver_partial_solve_wit_7 : Prop :=
  forall (n : Int) (eu : Int) (ev : Int) ,
forall (PreH1 : (n >= 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) ,
  (intArray.undef_seg ev ((1 + 1) + 1) (n - 1))
  ** (((ev + ((((0 : Int) + 1) + 1) * sizeof(INT)))) # Int |-> (4))
  ** (intArray.undef_seg eu ((1 + 1) + 1) (n - 1))
  ** (((eu + ((((0 : Int) + 1) + 1) * sizeof(INT)))) # Int |-> (1))
  ** (((ev + (((0 : Int) + 1) * sizeof(INT)))) # Int |-> (3))
  ** (((eu + (((0 : Int) + 1) * sizeof(INT)))) # Int |-> (1))
  ** (((ev + ((0 : Int) * sizeof(INT)))) # Int |-> (2))
  ** (((eu + ((0 : Int) * sizeof(INT)))) # Int |-> (1))
|--
  “ (n >= 6) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100000) ”
  &&  (((eu + (((((0 : Int) + 1) + 1) + 1) * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_missing_i eu ((((0 : Int) + 1) + 1) + 1) ((1 + 1) + 1) (n - 1))
  ** (intArray.undef_seg ev ((1 + 1) + 1) (n - 1))
  ** (((ev + ((((0 : Int) + 1) + 1) * sizeof(INT)))) # Int |-> (4))
  ** (((eu + ((((0 : Int) + 1) + 1) * sizeof(INT)))) # Int |-> (1))
  ** (((ev + (((0 : Int) + 1) * sizeof(INT)))) # Int |-> (3))
  ** (((eu + (((0 : Int) + 1) * sizeof(INT)))) # Int |-> (1))
  ** (((ev + ((0 : Int) * sizeof(INT)))) # Int |-> (2))
  ** (((eu + ((0 : Int) * sizeof(INT)))) # Int |-> (1))

noncomputable def solver_partial_solve_wit_8 : Prop :=
  forall (n : Int) (eu : Int) (ev : Int) ,
forall (PreH1 : (n >= 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) ,
  (intArray.undef_seg eu (((1 + 1) + 1) + 1) (n - 1))
  ** (((eu + (((((0 : Int) + 1) + 1) + 1) * sizeof(INT)))) # Int |-> (2))
  ** (intArray.undef_seg ev ((1 + 1) + 1) (n - 1))
  ** (((ev + ((((0 : Int) + 1) + 1) * sizeof(INT)))) # Int |-> (4))
  ** (((eu + ((((0 : Int) + 1) + 1) * sizeof(INT)))) # Int |-> (1))
  ** (((ev + (((0 : Int) + 1) * sizeof(INT)))) # Int |-> (3))
  ** (((eu + (((0 : Int) + 1) * sizeof(INT)))) # Int |-> (1))
  ** (((ev + ((0 : Int) * sizeof(INT)))) # Int |-> (2))
  ** (((eu + ((0 : Int) * sizeof(INT)))) # Int |-> (1))
|--
  “ (n >= 6) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100000) ”
  &&  (((ev + (((((0 : Int) + 1) + 1) + 1) * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_missing_i ev ((((0 : Int) + 1) + 1) + 1) ((1 + 1) + 1) (n - 1))
  ** (intArray.undef_seg eu (((1 + 1) + 1) + 1) (n - 1))
  ** (((eu + (((((0 : Int) + 1) + 1) + 1) * sizeof(INT)))) # Int |-> (2))
  ** (((ev + ((((0 : Int) + 1) + 1) * sizeof(INT)))) # Int |-> (4))
  ** (((eu + ((((0 : Int) + 1) + 1) * sizeof(INT)))) # Int |-> (1))
  ** (((ev + (((0 : Int) + 1) * sizeof(INT)))) # Int |-> (3))
  ** (((eu + (((0 : Int) + 1) * sizeof(INT)))) # Int |-> (1))
  ** (((ev + ((0 : Int) * sizeof(INT)))) # Int |-> (2))
  ** (((eu + ((0 : Int) * sizeof(INT)))) # Int |-> (1))

noncomputable def solver_partial_solve_wit_9 : Prop :=
  forall (n : Int) (eu : Int) (ev : Int) ,
forall (PreH1 : (n >= 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) ,
  (intArray.undef_seg ev (((1 + 1) + 1) + 1) (n - 1))
  ** (((ev + (((((0 : Int) + 1) + 1) + 1) * sizeof(INT)))) # Int |-> (5))
  ** (intArray.undef_seg eu (((1 + 1) + 1) + 1) (n - 1))
  ** (((eu + (((((0 : Int) + 1) + 1) + 1) * sizeof(INT)))) # Int |-> (2))
  ** (((ev + ((((0 : Int) + 1) + 1) * sizeof(INT)))) # Int |-> (4))
  ** (((eu + ((((0 : Int) + 1) + 1) * sizeof(INT)))) # Int |-> (1))
  ** (((ev + (((0 : Int) + 1) * sizeof(INT)))) # Int |-> (3))
  ** (((eu + (((0 : Int) + 1) * sizeof(INT)))) # Int |-> (1))
  ** (((ev + ((0 : Int) * sizeof(INT)))) # Int |-> (2))
  ** (((eu + ((0 : Int) * sizeof(INT)))) # Int |-> (1))
|--
  “ (n >= 6) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100000) ”
  &&  (((eu + ((((((0 : Int) + 1) + 1) + 1) + 1) * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_missing_i eu (((((0 : Int) + 1) + 1) + 1) + 1) (((1 + 1) + 1) + 1) (n - 1))
  ** (intArray.undef_seg ev (((1 + 1) + 1) + 1) (n - 1))
  ** (((ev + (((((0 : Int) + 1) + 1) + 1) * sizeof(INT)))) # Int |-> (5))
  ** (((eu + (((((0 : Int) + 1) + 1) + 1) * sizeof(INT)))) # Int |-> (2))
  ** (((ev + ((((0 : Int) + 1) + 1) * sizeof(INT)))) # Int |-> (4))
  ** (((eu + ((((0 : Int) + 1) + 1) * sizeof(INT)))) # Int |-> (1))
  ** (((ev + (((0 : Int) + 1) * sizeof(INT)))) # Int |-> (3))
  ** (((eu + (((0 : Int) + 1) * sizeof(INT)))) # Int |-> (1))
  ** (((ev + ((0 : Int) * sizeof(INT)))) # Int |-> (2))
  ** (((eu + ((0 : Int) * sizeof(INT)))) # Int |-> (1))

noncomputable def solver_partial_solve_wit_10 : Prop :=
  forall (n : Int) (eu : Int) (ev : Int) ,
forall (PreH1 : (n >= 6)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) ,
  (intArray.undef_seg eu ((((1 + 1) + 1) + 1) + 1) (n - 1))
  ** (((eu + ((((((0 : Int) + 1) + 1) + 1) + 1) * sizeof(INT)))) # Int |-> (2))
  ** (intArray.undef_seg ev (((1 + 1) + 1) + 1) (n - 1))
  ** (((ev + (((((0 : Int) + 1) + 1) + 1) * sizeof(INT)))) # Int |-> (5))
  ** (((eu + (((((0 : Int) + 1) + 1) + 1) * sizeof(INT)))) # Int |-> (2))
  ** (((ev + ((((0 : Int) + 1) + 1) * sizeof(INT)))) # Int |-> (4))
  ** (((eu + ((((0 : Int) + 1) + 1) * sizeof(INT)))) # Int |-> (1))
  ** (((ev + (((0 : Int) + 1) * sizeof(INT)))) # Int |-> (3))
  ** (((eu + (((0 : Int) + 1) * sizeof(INT)))) # Int |-> (1))
  ** (((ev + ((0 : Int) * sizeof(INT)))) # Int |-> (2))
  ** (((eu + ((0 : Int) * sizeof(INT)))) # Int |-> (1))
|--
  “ (n >= 6) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100000) ”
  &&  (((ev + ((((((0 : Int) + 1) + 1) + 1) + 1) * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_missing_i ev (((((0 : Int) + 1) + 1) + 1) + 1) (((1 + 1) + 1) + 1) (n - 1))
  ** (intArray.undef_seg eu ((((1 + 1) + 1) + 1) + 1) (n - 1))
  ** (((eu + ((((((0 : Int) + 1) + 1) + 1) + 1) * sizeof(INT)))) # Int |-> (2))
  ** (((ev + (((((0 : Int) + 1) + 1) + 1) * sizeof(INT)))) # Int |-> (5))
  ** (((eu + (((((0 : Int) + 1) + 1) + 1) * sizeof(INT)))) # Int |-> (2))
  ** (((ev + ((((0 : Int) + 1) + 1) * sizeof(INT)))) # Int |-> (4))
  ** (((eu + ((((0 : Int) + 1) + 1) * sizeof(INT)))) # Int |-> (1))
  ** (((ev + (((0 : Int) + 1) * sizeof(INT)))) # Int |-> (3))
  ** (((eu + (((0 : Int) + 1) * sizeof(INT)))) # Int |-> (1))
  ** (((ev + ((0 : Int) * sizeof(INT)))) # Int |-> (2))
  ** (((eu + ((0 : Int) * sizeof(INT)))) # Int |-> (1))

noncomputable def solver_partial_solve_wit_11 : Prop :=
  forall (n : Int) (eu : Int) (ev : Int) (v : Int) (m : Int) (us : (List Int)) (vs : (List Int)) ,
forall (PreH1 : (v <= n)) (PreH2 : (6 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (7 <= v)) (PreH5 : (v <= (n + 1))) (PreH6 : (m = (v - 2))) (PreH7 : (((@Zlength Int) (us)) = m)) (PreH8 : (((@Zlength Int) (vs)) = m)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((i = 3) ∨ (i = 4)) -> ((Znth i us (0 : Int)) = 2)) ∧ (((i ≠ 3) ∧ (i ≠ 4)) -> ((Znth i us (0 : Int)) = 1))) ∧ ((Znth i vs (0 : Int)) = (i + 2))))) ,
  (intArray.seg eu (0 : Int) m us)
  ** (intArray.undef_seg eu m (n - 1))
  ** (intArray.seg ev (0 : Int) m vs)
  ** (intArray.undef_seg ev m (n - 1))
|--
  “ (v <= n) ” &&
  “ (6 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (7 <= v) ” &&
  “ (v <= (n + 1)) ” &&
  “ (m = (v - 2)) ” &&
  “ (((@Zlength Int) (us)) = m) ” &&
  “ (((@Zlength Int) (vs)) = m) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((i = 3) ∨ (i = 4)) -> ((Znth i us (0 : Int)) = 2)) ∧ (((i ≠ 3) ∧ (i ≠ 4)) -> ((Znth i us (0 : Int)) = 1))) ∧ ((Znth i vs (0 : Int)) = (i + 2)))) ”
  &&  (((eu + (m * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg eu (m + 1) (n - 1))
  ** (intArray.seg eu (0 : Int) m us)
  ** (intArray.seg ev (0 : Int) m vs)
  ** (intArray.undef_seg ev m (n - 1))

noncomputable def solver_partial_solve_wit_12 : Prop :=
  forall (n : Int) (eu : Int) (ev : Int) (v : Int) (m : Int) (us : (List Int)) (vs : (List Int)) ,
forall (PreH1 : (v <= n)) (PreH2 : (6 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (7 <= v)) (PreH5 : (v <= (n + 1))) (PreH6 : (m = (v - 2))) (PreH7 : (((@Zlength Int) (us)) = m)) (PreH8 : (((@Zlength Int) (vs)) = m)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((i = 3) ∨ (i = 4)) -> ((Znth i us (0 : Int)) = 2)) ∧ (((i ≠ 3) ∧ (i ≠ 4)) -> ((Znth i us (0 : Int)) = 1))) ∧ ((Znth i vs (0 : Int)) = (i + 2))))) ,
  (intArray.seg eu (0 : Int) (m + 1) (us ++ (1 :: (@List.nil Int))))
  ** (intArray.undef_seg eu (m + 1) (n - 1))
  ** (intArray.seg ev (0 : Int) m vs)
  ** (intArray.undef_seg ev m (n - 1))
|--
  “ (v <= n) ” &&
  “ (6 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (7 <= v) ” &&
  “ (v <= (n + 1)) ” &&
  “ (m = (v - 2)) ” &&
  “ (((@Zlength Int) (us)) = m) ” &&
  “ (((@Zlength Int) (vs)) = m) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((((i = 3) ∨ (i = 4)) -> ((Znth i us (0 : Int)) = 2)) ∧ (((i ≠ 3) ∧ (i ≠ 4)) -> ((Znth i us (0 : Int)) = 1))) ∧ ((Znth i vs (0 : Int)) = (i + 2)))) ”
  &&  (((ev + (m * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ev (m + 1) (n - 1))
  ** (intArray.seg eu (0 : Int) (m + 1) (us ++ (1 :: (@List.nil Int))))
  ** (intArray.undef_seg eu (m + 1) (n - 1))
  ** (intArray.seg ev (0 : Int) m vs)


structure VC_Correct : Type where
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
  proof_of_solver_entail_wit_1 : solver_entail_wit_1
  proof_of_solver_entail_wit_2 : solver_entail_wit_2
  proof_of_solver_return_wit_1 : solver_return_wit_1
  proof_of_solver_return_wit_2 : solver_return_wit_2

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P045_959C_mahmoud_and_ehab_and_the_wrong_algorithm_goal
