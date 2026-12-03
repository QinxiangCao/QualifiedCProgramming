import SimpleC.SL.LeanPrinterPrelude

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.Verification.BuiltIn.undef_uint64_array_strategy_goal

open AUXLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC


local instance undef_uint64_arrayStrategyGoalSacContext : SacContext := { CRules := naive_C_Rules }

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


noncomputable def undef_uint64_array_strategy13 : Prop :=
  forall (i : Int) (y : Int) (x : Int) (p : Int),
    TT &&
    (“ (i = x) ”) &&
    (“ (i < y) ”) &&
    emp **
    ((uint64Array.undef_missing_i p i x y))
    |--
    (
    TT &&
    emp **
    ((uint64Array.undef_seg p (x + (1 : Int)) y))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def undef_uint64_array_strategy14 : Prop :=
  forall (x : Int) (i : Int) (y : Int) (p : Int),
    TT &&
    (“ ((i + (1 : Int)) = y) ”) &&
    (“ (x <= i) ”) &&
    emp **
    ((uint64Array.undef_missing_i p i x y))
    |--
    (
    TT &&
    emp **
    ((uint64Array.undef_seg p x i))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def undef_uint64_array_strategy16 : Prop :=
  forall (p : Int) (n : Int),
    TT &&
    emp **
    ((uint64Array.undef_full p n))
    |--
    (
    TT &&
    emp
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp **
    ((uint64Array.undef_full p n)))
    )

noncomputable def undef_uint64_array_strategy17 : Prop :=
  forall (p : Int) (y : Int) (x : Int),
    TT &&
    emp **
    ((uint64Array.undef_seg p x y))
    |--
    (
    TT &&
    emp
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp **
    ((uint64Array.undef_seg p x y)))
    )

noncomputable def undef_uint64_array_strategy3 : Prop :=
  forall (x : Int) (y : Int) (p : Int),
    TT &&
    (“ (x < y) ”) &&
    emp **
    ((uint64Array.undef_seg p x y))
    |--
    (
    TT &&
    emp **
    ((uint64Array.undef_seg p (x + (1 : Int)) y))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp **
    (((p + x * (CNotationContext.sizeof_front_end_type FET_uint64)) # UINT64 |->_)))
    )

noncomputable def undef_uint64_array_strategy4 : Prop :=
  forall (i : Int) (y : Int) (x : Int) (p : Int),
    TT &&
    (“ (x <= i) ”) &&
    (“ (i < y) ”) &&
    emp **
    ((uint64Array.undef_seg p x y))
    |--
    (
    TT &&
    emp **
    ((uint64Array.undef_missing_i p i x y))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp **
    (((p + i * (CNotationContext.sizeof_front_end_type FET_uint64)) # UINT64 |->_)))
    )

noncomputable def undef_uint64_array_strategy6 : Prop :=
  forall (x : Int) (y : Int) (z : Int) (p : Int),
    TT &&
    (“ (y <= z) ”) &&
    (“ (x <= y) ”) &&
    emp **
    ((uint64Array.undef_seg p x y)) **
    ((uint64Array.undef_seg p y z))
    |--
    (
    TT &&
    emp
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp **
    ((uint64Array.undef_seg p x z)))
    )

noncomputable def undef_uint64_array_strategy7 : Prop :=
  forall (x : Int) (y : Int) (z : Int) (p : Int),
    TT &&
    (“ (y <= z) ”) &&
    (“ (x <= y) ”) &&
    emp **
    ((uint64Array.undef_seg p x z))
    |--
    (
    TT &&
    emp
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp **
    ((uint64Array.undef_seg p x y)) **
    ((uint64Array.undef_seg p y z)))
    )

noncomputable def undef_uint64_array_strategy8 : Prop :=
  TT &&
  emp
  |--
  (
  TT &&
  emp
  ) ** (
  ALL p : Int, ALL x : Int, 
(
    TT &&
    emp) -* (
    TT &&
    emp **
    ((uint64Array.undef_seg p x x)))
    )

noncomputable def undef_uint64_array_strategy9 : Prop :=
  forall (p : Int) (n : Int),
    TT &&
    emp **
    ((uint64Array.undef_full p n))
    |--
    (
    TT &&
    emp
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp **
    ((uint64Array.undef_seg p (0 : Int) n)))
    )

noncomputable def undef_uint64_array_strategy10 : Prop :=
  forall (n : Int),
    TT &&
    (“ (n = (0 : Int)) ”) &&
    emp
    |--
    (
    TT &&
    emp
    ) ** (
    ALL p : Int, 
(
      TT &&
      emp) -* (
      TT &&
      emp **
      ((uint64Array.undef_full p n)))
      )

noncomputable def undef_uint64_array_strategy11 : Prop :=
  forall (x : Int) (y : Int) (p : Int),
    TT &&
    (“ (x = y) ”) &&
    emp **
    ((uint64Array.undef_seg p x y))
    |--
    (
    TT &&
    emp
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def undef_uint64_array_strategy12 : Prop :=
  forall (x1 : Int) (x : Int) (y : Int) (y1 : Int) (p : Int),
    TT &&
    (“ (y1 = y) ”) &&
    (“ (x1 = x) ”) &&
    emp **
    ((uint64Array.undef_seg p x y))
    |--
    (
    TT &&
    emp
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp **
    ((uint64Array.undef_seg p x1 y1)))
    )

noncomputable def undef_uint64_array_strategy15 : Prop :=
  forall (n : Int) (p : Int),
    TT &&
    (“ ((0 : Int) < n) ”) &&
    emp **
    ((uint64Array.undef_full p n))
    |--
    (
    TT &&
    emp **
    ((uint64Array.undef_seg p (1 : Int) n))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp **
    (((p + (0 : Int) * (CNotationContext.sizeof_front_end_type FET_uint64)) # UINT64 |->_)))
    )

noncomputable def undef_uint64_array_strategy2 : Prop :=
  forall (i : Int) (n : Int) (p : Int),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < n) ”) &&
    emp **
    ((uint64Array.undef_missing_i p i (0 : Int) n)) **
    (((p + i * (CNotationContext.sizeof_front_end_type FET_uint64)) # UINT64 |->_))
    |--
    (
    TT &&
    emp **
    ((uint64Array.undef_full p n))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def undef_uint64_array_strategy5 : Prop :=
  forall (i : Int) (y : Int) (x : Int) (p : Int),
    TT &&
    (“ (x <= i) ”) &&
    (“ (i < y) ”) &&
    emp **
    ((uint64Array.undef_missing_i p i x y)) **
    (((p + i * (CNotationContext.sizeof_front_end_type FET_uint64)) # UINT64 |->_))
    |--
    (
    TT &&
    emp **
    ((uint64Array.undef_seg p x y))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp)
    )

noncomputable def undef_uint64_array_strategy1 : Prop :=
  forall (i : Int) (n : Int) (p : Int),
    TT &&
    (“ ((0 : Int) <= i) ”) &&
    (“ (i < n) ”) &&
    emp **
    ((uint64Array.undef_full p n))
    |--
    (
    TT &&
    emp **
    ((uint64Array.undef_missing_i p i (0 : Int) n))
    ) ** (
(
    TT &&
    emp) -* (
    TT &&
    emp **
    (((p + i * (CNotationContext.sizeof_front_end_type FET_uint64)) # UINT64 |->_)))
    )

structure undef_uint64_array_Strategy_Correct : Type where
  undef_uint64_array_strategy13_correctness : undef_uint64_array_strategy13
  undef_uint64_array_strategy14_correctness : undef_uint64_array_strategy14
  undef_uint64_array_strategy16_correctness : undef_uint64_array_strategy16
  undef_uint64_array_strategy17_correctness : undef_uint64_array_strategy17
  undef_uint64_array_strategy3_correctness : undef_uint64_array_strategy3
  undef_uint64_array_strategy4_correctness : undef_uint64_array_strategy4
  undef_uint64_array_strategy6_correctness : undef_uint64_array_strategy6
  undef_uint64_array_strategy7_correctness : undef_uint64_array_strategy7
  undef_uint64_array_strategy8_correctness : undef_uint64_array_strategy8
  undef_uint64_array_strategy9_correctness : undef_uint64_array_strategy9
  undef_uint64_array_strategy10_correctness : undef_uint64_array_strategy10
  undef_uint64_array_strategy11_correctness : undef_uint64_array_strategy11
  undef_uint64_array_strategy12_correctness : undef_uint64_array_strategy12
  undef_uint64_array_strategy15_correctness : undef_uint64_array_strategy15
  undef_uint64_array_strategy2_correctness : undef_uint64_array_strategy2
  undef_uint64_array_strategy5_correctness : undef_uint64_array_strategy5
  undef_uint64_array_strategy1_correctness : undef_uint64_array_strategy1

end SimpleC.Verification.BuiltIn.undef_uint64_array_strategy_goal
